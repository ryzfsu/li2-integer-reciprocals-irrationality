/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G008.Coordinates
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
def q11EdgeS004G008082P01U : Rat := ((77421761383676566127 : Rat) / 42736911874187802500)
def q11EdgeS004G008082P01LogArgument : Rat := ((6746823796275493169641177314006203780129 : Rat) / 1826443636542094389660469039779006250000)
def q11EdgeS004G008082P01AtanArgument : Rat := ((77421761383676566127 : Rat) / 27435281309375000000)
theorem q11EdgeS004G008082P01U_exact : q11EdgeS004G008082X - pinnedEdge 1 = q11EdgeS004G008082P01U := by
  have hBridge1 : q11EdgeS004G008082X = N3.frac (186896206672993984129) (85473823748375605000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42736911874187802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186896206672993984129 : Int) * 32 - (12 : Int) * 85473823748375605000) * (42736911874187802500 : Int) = (77421761383676566127 : Int) * 85473823748375605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G008082X - pinnedEdge 1) = N3.frac (77421761383676566127) (42736911874187802500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G008082P01U = N3.frac (77421761383676566127) (42736911874187802500) := rfl
  have hInt9 : (42736911874187802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (42736911874187802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (77421761383676566127 : Int) * 42736911874187802500 = (77421761383676566127 : Int) * 42736911874187802500 := rfl
  have hBridge12 : (q11EdgeS004G008082X - pinnedEdge 1) = q11EdgeS004G008082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G008082P01LogArgument_exact : q11EdgeS004G008082P01U ^ 2 + q11EdgeS004G008082Y ^ 2 = q11EdgeS004G008082P01LogArgument := by
  have hBridge1 : q11EdgeS004G008082P01U = N3.frac (77421761383676566127) (42736911874187802500) := rfl
  have hInt2 : (42736911874187802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (42736911874187802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1826443636542094389660469039779006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (77421761383676566127 : Int) * (77421761383676566127 : Int) * (1826443636542094389660469039779006250000 : Int) = (5994129135750951955178286689006203780129 : Int) * 42736911874187802500 * 42736911874187802500 := rfl
  have hBridge6 : (q11EdgeS004G008082P01U * q11EdgeS004G008082P01U) = N3.frac (5994129135750951955178286689006203780129) (1826443636542094389660469039779006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P01U ^ 2) = (q11EdgeS004G008082P01U * q11EdgeS004G008082P01U) := pow_two q11EdgeS004G008082P01U
  have hBridge8 : (q11EdgeS004G008082P01U ^ 2) = N3.frac (5994129135750951955178286689006203780129) (1826443636542094389660469039779006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082Y = N3.frac (10974112523750000) (17094764749675121) := rfl
  have hInt10 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (292230981846735102345675046364641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10974112523750000 : Int) * (10974112523750000 : Int) * (292230981846735102345675046364641 : Int) = (120431145683926594314062500000000 : Int) * 17094764749675121 * 17094764749675121 := rfl
  have hBridge14 : (q11EdgeS004G008082Y * q11EdgeS004G008082Y) = N3.frac (120431145683926594314062500000000) (292230981846735102345675046364641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G008082Y ^ 2) = (q11EdgeS004G008082Y * q11EdgeS004G008082Y) := pow_two q11EdgeS004G008082Y
  have hBridge16 : (q11EdgeS004G008082Y ^ 2) = N3.frac (120431145683926594314062500000000) (292230981846735102345675046364641) := hBridge15.trans hBridge14
  have hInt17 : (1826443636542094389660469039779006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (292230981846735102345675046364641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1826443636542094389660469039779006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((5994129135750951955178286689006203780129 : Int) * 292230981846735102345675046364641 + (120431145683926594314062500000000 : Int) * 1826443636542094389660469039779006250000) * (1826443636542094389660469039779006250000 : Int) = (6746823796275493169641177314006203780129 : Int) * 1826443636542094389660469039779006250000 * 292230981846735102345675046364641 := rfl
  have hBridge21 : ((q11EdgeS004G008082P01U ^ 2) + (q11EdgeS004G008082Y ^ 2)) = N3.frac (6746823796275493169641177314006203780129) (1826443636542094389660469039779006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G008082P01LogArgument = N3.frac (6746823796275493169641177314006203780129) (1826443636542094389660469039779006250000) := rfl
  have hInt23 : (1826443636542094389660469039779006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1826443636542094389660469039779006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6746823796275493169641177314006203780129 : Int) * 1826443636542094389660469039779006250000 = (6746823796275493169641177314006203780129 : Int) * 1826443636542094389660469039779006250000 := rfl
  have hBridge26 : ((q11EdgeS004G008082P01U ^ 2) + (q11EdgeS004G008082Y ^ 2)) = q11EdgeS004G008082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G008082P01AtanArgument_exact : q11EdgeS004G008082P01U / q11EdgeS004G008082Y = q11EdgeS004G008082P01AtanArgument := by
  have hBridge1 : q11EdgeS004G008082P01U = N3.frac (77421761383676566127) (42736911874187802500) := rfl
  have hBridge2 : q11EdgeS004G008082Y = N3.frac (10974112523750000) (17094764749675121) := rfl
  have hInt3 : (42736911874187802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27435281309375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10974112523750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (77421761383676566127 : Int) * 17094764749675121 * (27435281309375000000 : Int) = (77421761383676566127 : Int) * 42736911874187802500 * (10974112523750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G008082P01U / q11EdgeS004G008082Y) = N3.frac (77421761383676566127) (27435281309375000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G008082P01AtanArgument = N3.frac (77421761383676566127) (27435281309375000000) := rfl
  have hInt10 : (27435281309375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (27435281309375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77421761383676566127 : Int) * 27435281309375000000 = (77421761383676566127 : Int) * 27435281309375000000 := rfl
  have hBridge13 : (q11EdgeS004G008082P01U / q11EdgeS004G008082Y) = q11EdgeS004G008082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G008082P01LogK : Int := 2
def q11EdgeS004G008082P01LogDown : Rat := ((507695054623 : Rat) / 549755813888)
def q11EdgeS004G008082P01LogUp : Rat := ((1015390109247 : Rat) / 1099511627776)
def q11EdgeS004G008082P01LogY : Rat := ((-42060759265 : Rat) / 1057450868511)
theorem q11EdgeS004G008082P01LogK_exact : logRed q11EdgeS004G008082P01LogArgument = q11EdgeS004G008082P01LogK := by
  have hBridge1 : q11EdgeS004G008082P01LogArgument = N3.frac (6746823796275493169641177314006203780129) (1826443636542094389660469039779006250000) := rfl
  have hInt2 : (1826443636542094389660469039779006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-572156278702015837083016250104887454031 : Int) * 6746823796275493169641177314006203780129 + (2113526811943438785865033430500342589747 : Int) * 1826443636542094389660469039779006250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G008082P01LogArgument.num = (6746823796275493169641177314006203780129 : Int) ∧ q11EdgeS004G008082P01LogArgument.den = (1826443636542094389660469039779006250000 : Nat) := N3.canonical hInt2 (-572156278702015837083016250104887454031) (2113526811943438785865033430500342589747) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 6746823796275493169641177314006203780129 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (6746823796275493169641177314006203780129 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 6746823796275493169641177314006203780129 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1826443636542094389660469039779006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1826443636542094389660469039779006250000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1826443636542094389660469039779006250000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1826443636542094389660469039779006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6746823796275493169641177314006203780129 : Int) * 1 * (7305774546168377558641876159116025000000 : Int) = (6746823796275493169641177314006203780129 : Int) * 1826443636542094389660469039779006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G008082P01LogArgument / pow2z (2 : Int)) = N3.frac (6746823796275493169641177314006203780129) (7305774546168377558641876159116025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (7305774546168377558641876159116025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7305774546168377558641876159116024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (6746823796275493169641177314006203780129 : Int) * 3 ≤ (4 : Int) * 7305774546168377558641876159116025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8982626795847030725643972694445488659613 rfl
  have hBridge42 : (q11EdgeS004G008082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (7305774546168377558641876159116025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7305774546168377558641876159116024999999 rfl
  have hInt45 : (2 : Int) * 7305774546168377558641876159116025000000 ≤ (6746823796275493169641177314006203780129 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5628922296489724391639779623786561340387 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G008082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 130 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G008082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G008082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6746823796275493169641177314006203780129 : Int) - (Nat.log2 1826443636542094389660469039779006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G008082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G008082P01LogDown_exact : rdn (q11EdgeS004G008082P01LogArgument / pow2z q11EdgeS004G008082P01LogK) = q11EdgeS004G008082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G008082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G008082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G008082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P01LogArgument = N3.frac (6746823796275493169641177314006203780129) (1826443636542094389660469039779006250000) := rfl
  have hInt10 : (1826443636542094389660469039779006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6746823796275493169641177314006203780129 : Int) * 1 * (7305774546168377558641876159116025000000 : Int) = (6746823796275493169641177314006203780129 : Int) * 1826443636542094389660469039779006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P01LogArgument / pow2z q11EdgeS004G008082P01LogK) = N3.frac (6746823796275493169641177314006203780129) (7305774546168377558641876159116025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7305774546168377558641876159116025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1015390109246 : Int) * 7305774546168377558641876159116025000000 ≤ (6746823796275493169641177314006203780129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 164341109391169764781098512734043263104 rfl
  have hInt18 : (6746823796275493169641177314006203780129 : Int) * 1099511627776 < ((1015390109246 : Int)+1) * 7305774546168377558641876159116025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7141433436777207793860777646381981736895 rfl
  have hBridge19 : (rdn (q11EdgeS004G008082P01LogArgument / pow2z q11EdgeS004G008082P01LogK)) = N3.frac (1015390109246) 1099511627776 := root129_rdn_cert (1015390109246 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G008082P01LogDown = N3.frac (507695054623) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1015390109246 : Int) * 549755813888 = (507695054623 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G008082P01LogArgument / pow2z q11EdgeS004G008082P01LogK)) = q11EdgeS004G008082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G008082P01LogUp_exact : rup (q11EdgeS004G008082P01LogArgument / pow2z q11EdgeS004G008082P01LogK) = q11EdgeS004G008082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G008082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G008082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G008082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P01LogArgument = N3.frac (6746823796275493169641177314006203780129) (1826443636542094389660469039779006250000) := rfl
  have hInt10 : (1826443636542094389660469039779006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6746823796275493169641177314006203780129 : Int) * 1 * (7305774546168377558641876159116025000000 : Int) = (6746823796275493169641177314006203780129 : Int) * 1826443636542094389660469039779006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P01LogArgument / pow2z q11EdgeS004G008082P01LogK) = N3.frac (6746823796275493169641177314006203780129) (7305774546168377558641876159116025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7305774546168377558641876159116025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1015390109247 : Int)-1) * 7305774546168377558641876159116025000000 < (6746823796275493169641177314006203780129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 164341109391169764781098512734043263103 rfl
  have hInt18 : (6746823796275493169641177314006203780129 : Int) * 1099511627776 ≤ (1015390109247 : Int) * 7305774546168377558641876159116025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7141433436777207793860777646381981736896 rfl
  have hBridge19 : (rup (q11EdgeS004G008082P01LogArgument / pow2z q11EdgeS004G008082P01LogK)) = N3.frac (1015390109247) 1099511627776 := root129_rup_cert (1015390109247 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G008082P01LogUp = N3.frac (1015390109247) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1015390109247 : Int) * 1099511627776 = (1015390109247 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G008082P01LogArgument / pow2z q11EdgeS004G008082P01LogK)) = q11EdgeS004G008082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G008082P01LogY_exact : logCoordinate q11EdgeS004G008082P01LogDown = q11EdgeS004G008082P01LogY := by
  have hBridge1 : q11EdgeS004G008082P01LogDown = N3.frac (507695054623) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((507695054623 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-42060759265 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G008082P01LogDown - (1 : Rat)) = N3.frac (-42060759265) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((507695054623 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1057450868511 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G008082P01LogDown + (1 : Rat)) = N3.frac (1057450868511) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1057450868511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1057450868511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-42060759265 : Int) * 549755813888 * (1057450868511 : Int) = (-42060759265 : Int) * 549755813888 * (1057450868511 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G008082P01LogDown - (1 : Rat)) / (q11EdgeS004G008082P01LogDown + (1 : Rat))) = N3.frac (-42060759265) (1057450868511) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G008082P01LogDown = ((q11EdgeS004G008082P01LogDown - (1 : Rat)) / (q11EdgeS004G008082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G008082P01LogDown = N3.frac (-42060759265) (1057450868511) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G008082P01LogY = N3.frac (-42060759265) (1057450868511) := rfl
  have hInt23 : (1057450868511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1057450868511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-42060759265 : Int) * 1057450868511 = (-42060759265 : Int) * 1057450868511 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G008082P01LogDown = q11EdgeS004G008082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G008082P01LogH0 : Rat := ((6413610807169531884378130942752948633069441691522575728001264627845376722977317867746859100907986640281622366784083744812 : Rat) / 6410227055316040172048594802736499645340904203114865286061639882304166550012815181003004028208274841031694443104578368537)
def q11EdgeS004G008082P01LogH1 : Rat := ((1912688692445931619913885658183891320022540326220895615237625507985225198714479556848938185942739 : Rat) / 5732618176460608766503764569941625081907110692581285331556050856460926238408279069294567918711897)
def q11EdgeS004G008082P01LogH2 : Rat := ((5132438220712271345371756251803177851307064826424811040672123331654558432 : Rat) / 25633188086397925506388450180034088772868010530059274566140881451075180285)
def q11EdgeS004G008082P01LogH3 : Rat := ((4590362622796533640604517431744619438068056909117 : Rat) / 32092996105652440445563338217102012852874000155119)
def q11EdgeS004G008082P01LogH4 : Rat := ((456153618507069810184828 : Rat) / 4100075244153783441642777)
def q11EdgeS004G008082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G008082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G008082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G008082P01LogP1 : Rat := ((1769107469948283340225 : Rat) / 1118202339314668211357121)
def q11EdgeS004G008082P01LogP2 : Rat := ((3129741240226816241739872574398283103050625 : Rat) / 1250376471648796380995974216250727773488597408641)
def q11EdgeS004G008082P01LogP3 : Rat := ((5536848607090465344674737568810628248799631093084149562273890625 : Rat) / 1398173895621705027621188191638223023974618756185051339971320806422282561)
def q11EdgeS004G008082P01LogP4 : Rat := ((9795280230776489891401622704395549939460855987472259755829425772293134773181312890625 : Rat) / 1563441320852893299955572155438625022338302916158532363151650233580252610474985200716700341466881)
def q11EdgeS004G008082P01LogP5 : Rat := ((17328903426503432992162248284685424813372108046788282215783838659531648771352515626579140715597725087890625 : Rat) / 1748243742358920046922344037109954448729337509940417805289538149719318150003495049364455644056802229372280302664885009601)
def q11EdgeS004G008082P01LogP6 : Rat := ((30656692497839626284296375130506506401321798777245751394081051505041850623917567057920053568894916600493293646334328574462890625 : Rat) / 1954890242397974505406915698231103804913462183085706840664823859516311002450294170341596812624335801772788840162098715687631669198850893324718721)
theorem q11EdgeS004G008082P01LogH6_exact : hsum (q11EdgeS004G008082P01LogY ^ 2) 6 0 = q11EdgeS004G008082P01LogH6 := by
  have hBridge1 : q11EdgeS004G008082P01LogY = N3.frac (-42060759265) (1057450868511) := rfl
  have hInt2 : (1057450868511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1057450868511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1118202339314668211357121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-42060759265 : Int) * (-42060759265 : Int) * (1118202339314668211357121 : Int) = (1769107469948283340225 : Int) * 1057450868511 * 1057450868511 := rfl
  have hBridge6 : (q11EdgeS004G008082P01LogY * q11EdgeS004G008082P01LogY) = N3.frac (1769107469948283340225) (1118202339314668211357121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P01LogY ^ 2) = (q11EdgeS004G008082P01LogY * q11EdgeS004G008082P01LogY) := pow_two q11EdgeS004G008082P01LogY
  have hBridge8 : (q11EdgeS004G008082P01LogY ^ 2) = N3.frac (1769107469948283340225) (1118202339314668211357121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G008082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G008082P01LogH5_exact : hsum (q11EdgeS004G008082P01LogY ^ 2) 5 1 = q11EdgeS004G008082P01LogH5 := by
  have hBridge1 : q11EdgeS004G008082P01LogY = N3.frac (-42060759265) (1057450868511) := rfl
  have hInt2 : (1057450868511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1057450868511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1118202339314668211357121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-42060759265 : Int) * (-42060759265 : Int) * (1118202339314668211357121 : Int) = (1769107469948283340225 : Int) * 1057450868511 * 1057450868511 := rfl
  have hBridge6 : (q11EdgeS004G008082P01LogY * q11EdgeS004G008082P01LogY) = N3.frac (1769107469948283340225) (1118202339314668211357121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P01LogY ^ 2) = (q11EdgeS004G008082P01LogY * q11EdgeS004G008082P01LogY) := pow_two q11EdgeS004G008082P01LogY
  have hBridge8 : (q11EdgeS004G008082P01LogY ^ 2) = N3.frac (1769107469948283340225) (1118202339314668211357121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1118202339314668211357121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1769107469948283340225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1118202339314668211357121 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G008082P01LogY ^ 2) * q11EdgeS004G008082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G008082P01LogY ^ 2) * q11EdgeS004G008082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G008082P01LogY ^ 2) * q11EdgeS004G008082P01LogH6)) = q11EdgeS004G008082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P01LogY ^ 2) 5 0 q11EdgeS004G008082P01LogH6 q11EdgeS004G008082P01LogH5 q11EdgeS004G008082P01LogH6_exact hBridge32
theorem q11EdgeS004G008082P01LogH4_exact : hsum (q11EdgeS004G008082P01LogY ^ 2) 4 2 = q11EdgeS004G008082P01LogH4 := by
  have hBridge1 : q11EdgeS004G008082P01LogY = N3.frac (-42060759265) (1057450868511) := rfl
  have hInt2 : (1057450868511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1057450868511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1118202339314668211357121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-42060759265 : Int) * (-42060759265 : Int) * (1118202339314668211357121 : Int) = (1769107469948283340225 : Int) * 1057450868511 * 1057450868511 := rfl
  have hBridge6 : (q11EdgeS004G008082P01LogY * q11EdgeS004G008082P01LogY) = N3.frac (1769107469948283340225) (1118202339314668211357121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P01LogY ^ 2) = (q11EdgeS004G008082P01LogY * q11EdgeS004G008082P01LogY) := pow_two q11EdgeS004G008082P01LogY
  have hBridge8 : (q11EdgeS004G008082P01LogY ^ 2) = N3.frac (1769107469948283340225) (1118202339314668211357121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P01LogH4 = N3.frac (456153618507069810184828) (4100075244153783441642777) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1118202339314668211357121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12300225732461350324928331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1769107469948283340225 : Int) * (1 : Int) * (12300225732461350324928331 : Int) = (1769107469948283340225 : Int) * 1118202339314668211357121 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G008082P01LogY ^ 2) * q11EdgeS004G008082P01LogH5) = N3.frac (1769107469948283340225) (12300225732461350324928331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12300225732461350324928331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4100075244153783441642777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12300225732461350324928331 + (1769107469948283340225 : Int) * 9) * (4100075244153783441642777 : Int) = (456153618507069810184828 : Int) * 9 * 12300225732461350324928331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G008082P01LogY ^ 2) * q11EdgeS004G008082P01LogH5)) = N3.frac (456153618507069810184828) (4100075244153783441642777) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4100075244153783441642777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4100075244153783441642777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (456153618507069810184828 : Int) * 4100075244153783441642777 = (456153618507069810184828 : Int) * 4100075244153783441642777 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G008082P01LogY ^ 2) * q11EdgeS004G008082P01LogH5)) = q11EdgeS004G008082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P01LogY ^ 2) 4 1 q11EdgeS004G008082P01LogH5 q11EdgeS004G008082P01LogH4 q11EdgeS004G008082P01LogH5_exact hBridge32
theorem q11EdgeS004G008082P01LogH3_exact : hsum (q11EdgeS004G008082P01LogY ^ 2) 3 3 = q11EdgeS004G008082P01LogH3 := by
  have hBridge1 : q11EdgeS004G008082P01LogY = N3.frac (-42060759265) (1057450868511) := rfl
  have hInt2 : (1057450868511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1057450868511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1118202339314668211357121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-42060759265 : Int) * (-42060759265 : Int) * (1118202339314668211357121 : Int) = (1769107469948283340225 : Int) * 1057450868511 * 1057450868511 := rfl
  have hBridge6 : (q11EdgeS004G008082P01LogY * q11EdgeS004G008082P01LogY) = N3.frac (1769107469948283340225) (1118202339314668211357121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P01LogY ^ 2) = (q11EdgeS004G008082P01LogY * q11EdgeS004G008082P01LogY) := pow_two q11EdgeS004G008082P01LogY
  have hBridge8 : (q11EdgeS004G008082P01LogY ^ 2) = N3.frac (1769107469948283340225) (1118202339314668211357121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P01LogH3 = N3.frac (4590362622796533640604517431744619438068056909117) (32092996105652440445563338217102012852874000155119) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P01LogH4 = N3.frac (456153618507069810184828) (4100075244153783441642777) := rfl
  have hInt19 : (1118202339314668211357121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4100075244153783441642777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4584713729378920063651905459586001836124857165017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1769107469948283340225 : Int) * (456153618507069810184828 : Int) * (4584713729378920063651905459586001836124857165017 : Int) = (806984773944796707515996022659657420457106300 : Int) * 1118202339314668211357121 * 4100075244153783441642777 := rfl
  have hBridge23 : ((q11EdgeS004G008082P01LogY ^ 2) * q11EdgeS004G008082P01LogH4) = N3.frac (806984773944796707515996022659657420457106300) (4584713729378920063651905459586001836124857165017) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4584713729378920063651905459586001836124857165017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32092996105652440445563338217102012852874000155119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4584713729378920063651905459586001836124857165017 + (806984773944796707515996022659657420457106300 : Int) * 7) * (32092996105652440445563338217102012852874000155119 : Int) = (4590362622796533640604517431744619438068056909117 : Int) * 7 * 4584713729378920063651905459586001836124857165017 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G008082P01LogY ^ 2) * q11EdgeS004G008082P01LogH4)) = N3.frac (4590362622796533640604517431744619438068056909117) (32092996105652440445563338217102012852874000155119) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32092996105652440445563338217102012852874000155119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32092996105652440445563338217102012852874000155119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4590362622796533640604517431744619438068056909117 : Int) * 32092996105652440445563338217102012852874000155119 = (4590362622796533640604517431744619438068056909117 : Int) * 32092996105652440445563338217102012852874000155119 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G008082P01LogY ^ 2) * q11EdgeS004G008082P01LogH4)) = q11EdgeS004G008082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P01LogY ^ 2) 3 2 q11EdgeS004G008082P01LogH4 q11EdgeS004G008082P01LogH3 q11EdgeS004G008082P01LogH4_exact hBridge32
theorem q11EdgeS004G008082P01LogH2_exact : hsum (q11EdgeS004G008082P01LogY ^ 2) 2 4 = q11EdgeS004G008082P01LogH2 := by
  have hBridge1 : q11EdgeS004G008082P01LogY = N3.frac (-42060759265) (1057450868511) := rfl
  have hInt2 : (1057450868511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1057450868511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1118202339314668211357121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-42060759265 : Int) * (-42060759265 : Int) * (1118202339314668211357121 : Int) = (1769107469948283340225 : Int) * 1057450868511 * 1057450868511 := rfl
  have hBridge6 : (q11EdgeS004G008082P01LogY * q11EdgeS004G008082P01LogY) = N3.frac (1769107469948283340225) (1118202339314668211357121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P01LogY ^ 2) = (q11EdgeS004G008082P01LogY * q11EdgeS004G008082P01LogY) := pow_two q11EdgeS004G008082P01LogY
  have hBridge8 : (q11EdgeS004G008082P01LogY ^ 2) = N3.frac (1769107469948283340225) (1118202339314668211357121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P01LogH2 = N3.frac (5132438220712271345371756251803177851307064826424811040672123331654558432) (25633188086397925506388450180034088772868010530059274566140881451075180285) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P01LogH3 = N3.frac (4590362622796533640604517431744619438068056909117) (32092996105652440445563338217102012852874000155119) := rfl
  have hInt19 : (1118202339314668211357121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32092996105652440445563338217102012852874000155119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5126637617279585101277690036006817754573602106011854913228176290215036057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1769107469948283340225 : Int) * (4590362622796533640604517431744619438068056909117 : Int) * (5126637617279585101277690036006817754573602106011854913228176290215036057 : Int) = (1160120686537248818813243159272019346692544082591225488789408287904475 : Int) * 1118202339314668211357121 * 32092996105652440445563338217102012852874000155119 := rfl
  have hBridge23 : ((q11EdgeS004G008082P01LogY ^ 2) * q11EdgeS004G008082P01LogH3) = N3.frac (1160120686537248818813243159272019346692544082591225488789408287904475) (5126637617279585101277690036006817754573602106011854913228176290215036057) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5126637617279585101277690036006817754573602106011854913228176290215036057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25633188086397925506388450180034088772868010530059274566140881451075180285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5126637617279585101277690036006817754573602106011854913228176290215036057 + (1160120686537248818813243159272019346692544082591225488789408287904475 : Int) * 5) * (25633188086397925506388450180034088772868010530059274566140881451075180285 : Int) = (5132438220712271345371756251803177851307064826424811040672123331654558432 : Int) * 5 * 5126637617279585101277690036006817754573602106011854913228176290215036057 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G008082P01LogY ^ 2) * q11EdgeS004G008082P01LogH3)) = N3.frac (5132438220712271345371756251803177851307064826424811040672123331654558432) (25633188086397925506388450180034088772868010530059274566140881451075180285) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25633188086397925506388450180034088772868010530059274566140881451075180285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25633188086397925506388450180034088772868010530059274566140881451075180285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5132438220712271345371756251803177851307064826424811040672123331654558432 : Int) * 25633188086397925506388450180034088772868010530059274566140881451075180285 = (5132438220712271345371756251803177851307064826424811040672123331654558432 : Int) * 25633188086397925506388450180034088772868010530059274566140881451075180285 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G008082P01LogY ^ 2) * q11EdgeS004G008082P01LogH3)) = q11EdgeS004G008082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P01LogY ^ 2) 2 3 q11EdgeS004G008082P01LogH3 q11EdgeS004G008082P01LogH2 q11EdgeS004G008082P01LogH3_exact hBridge32
theorem q11EdgeS004G008082P01LogH1_exact : hsum (q11EdgeS004G008082P01LogY ^ 2) 1 5 = q11EdgeS004G008082P01LogH1 := by
  have hBridge1 : q11EdgeS004G008082P01LogY = N3.frac (-42060759265) (1057450868511) := rfl
  have hInt2 : (1057450868511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1057450868511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1118202339314668211357121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-42060759265 : Int) * (-42060759265 : Int) * (1118202339314668211357121 : Int) = (1769107469948283340225 : Int) * 1057450868511 * 1057450868511 := rfl
  have hBridge6 : (q11EdgeS004G008082P01LogY * q11EdgeS004G008082P01LogY) = N3.frac (1769107469948283340225) (1118202339314668211357121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P01LogY ^ 2) = (q11EdgeS004G008082P01LogY * q11EdgeS004G008082P01LogY) := pow_two q11EdgeS004G008082P01LogY
  have hBridge8 : (q11EdgeS004G008082P01LogY ^ 2) = N3.frac (1769107469948283340225) (1118202339314668211357121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P01LogH1 = N3.frac (1912688692445931619913885658183891320022540326220895615237625507985225198714479556848938185942739) (5732618176460608766503764569941625081907110692581285331556050856460926238408279069294567918711897) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P01LogH2 = N3.frac (5132438220712271345371756251803177851307064826424811040672123331654558432) (25633188086397925506388450180034088772868010530059274566140881451075180285) := rfl
  have hInt19 : (1118202339314668211357121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25633188086397925506388450180034088772868010530059274566140881451075180285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5732618176460608766503764569941625081907110692581285331556050856460926238408279069294567918711897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1769107469948283340225 : Int) * (5132438220712271345371756251803177851307064826424811040672123331654558432 : Int) * (5732618176460608766503764569941625081907110692581285331556050856460926238408279069294567918711897 : Int) = (1815966959062031079297468203349626053503428693800504718941889164916452578386533750748879705440 : Int) * 1118202339314668211357121 * 25633188086397925506388450180034088772868010530059274566140881451075180285 := rfl
  have hBridge23 : ((q11EdgeS004G008082P01LogY ^ 2) * q11EdgeS004G008082P01LogH2) = N3.frac (1815966959062031079297468203349626053503428693800504718941889164916452578386533750748879705440) (5732618176460608766503764569941625081907110692581285331556050856460926238408279069294567918711897) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5732618176460608766503764569941625081907110692581285331556050856460926238408279069294567918711897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5732618176460608766503764569941625081907110692581285331556050856460926238408279069294567918711897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5732618176460608766503764569941625081907110692581285331556050856460926238408279069294567918711897 + (1815966959062031079297468203349626053503428693800504718941889164916452578386533750748879705440 : Int) * 3) * (5732618176460608766503764569941625081907110692581285331556050856460926238408279069294567918711897 : Int) = (1912688692445931619913885658183891320022540326220895615237625507985225198714479556848938185942739 : Int) * 3 * 5732618176460608766503764569941625081907110692581285331556050856460926238408279069294567918711897 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G008082P01LogY ^ 2) * q11EdgeS004G008082P01LogH2)) = N3.frac (1912688692445931619913885658183891320022540326220895615237625507985225198714479556848938185942739) (5732618176460608766503764569941625081907110692581285331556050856460926238408279069294567918711897) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5732618176460608766503764569941625081907110692581285331556050856460926238408279069294567918711897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5732618176460608766503764569941625081907110692581285331556050856460926238408279069294567918711897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1912688692445931619913885658183891320022540326220895615237625507985225198714479556848938185942739 : Int) * 5732618176460608766503764569941625081907110692581285331556050856460926238408279069294567918711897 = (1912688692445931619913885658183891320022540326220895615237625507985225198714479556848938185942739 : Int) * 5732618176460608766503764569941625081907110692581285331556050856460926238408279069294567918711897 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G008082P01LogY ^ 2) * q11EdgeS004G008082P01LogH2)) = q11EdgeS004G008082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P01LogY ^ 2) 1 4 q11EdgeS004G008082P01LogH2 q11EdgeS004G008082P01LogH1 q11EdgeS004G008082P01LogH2_exact hBridge32
theorem q11EdgeS004G008082P01LogH0_exact : hsum (q11EdgeS004G008082P01LogY ^ 2) 0 6 = q11EdgeS004G008082P01LogH0 := by
  have hBridge1 : q11EdgeS004G008082P01LogY = N3.frac (-42060759265) (1057450868511) := rfl
  have hInt2 : (1057450868511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1057450868511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1118202339314668211357121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-42060759265 : Int) * (-42060759265 : Int) * (1118202339314668211357121 : Int) = (1769107469948283340225 : Int) * 1057450868511 * 1057450868511 := rfl
  have hBridge6 : (q11EdgeS004G008082P01LogY * q11EdgeS004G008082P01LogY) = N3.frac (1769107469948283340225) (1118202339314668211357121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P01LogY ^ 2) = (q11EdgeS004G008082P01LogY * q11EdgeS004G008082P01LogY) := pow_two q11EdgeS004G008082P01LogY
  have hBridge8 : (q11EdgeS004G008082P01LogY ^ 2) = N3.frac (1769107469948283340225) (1118202339314668211357121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P01LogH0 = N3.frac (6413610807169531884378130942752948633069441691522575728001264627845376722977317867746859100907986640281622366784083744812) (6410227055316040172048594802736499645340904203114865286061639882304166550012815181003004028208274841031694443104578368537) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P01LogH1 = N3.frac (1912688692445931619913885658183891320022540326220895615237625507985225198714479556848938185942739) (5732618176460608766503764569941625081907110692581285331556050856460926238408279069294567918711897) := rfl
  have hInt19 : (1118202339314668211357121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5732618176460608766503764569941625081907110692581285331556050856460926238408279069294567918711897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6410227055316040172048594802736499645340904203114865286061639882304166550012815181003004028208274841031694443104578368537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1769107469948283340225 : Int) * (1912688692445931619913885658183891320022540326220895615237625507985225198714479556848938185942739 : Int) * (6410227055316040172048594802736499645340904203114865286061639882304166550012815181003004028208274841031694443104578368537 : Int) = (3383751853491712329536140016448987728537488407710441939624745541210172964502686743855072699711799249927923679505376275 : Int) * 1118202339314668211357121 * 5732618176460608766503764569941625081907110692581285331556050856460926238408279069294567918711897 := rfl
  have hBridge23 : ((q11EdgeS004G008082P01LogY ^ 2) * q11EdgeS004G008082P01LogH1) = N3.frac (3383751853491712329536140016448987728537488407710441939624745541210172964502686743855072699711799249927923679505376275) (6410227055316040172048594802736499645340904203114865286061639882304166550012815181003004028208274841031694443104578368537) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6410227055316040172048594802736499645340904203114865286061639882304166550012815181003004028208274841031694443104578368537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6410227055316040172048594802736499645340904203114865286061639882304166550012815181003004028208274841031694443104578368537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6410227055316040172048594802736499645340904203114865286061639882304166550012815181003004028208274841031694443104578368537 + (3383751853491712329536140016448987728537488407710441939624745541210172964502686743855072699711799249927923679505376275 : Int) * 1) * (6410227055316040172048594802736499645340904203114865286061639882304166550012815181003004028208274841031694443104578368537 : Int) = (6413610807169531884378130942752948633069441691522575728001264627845376722977317867746859100907986640281622366784083744812 : Int) * 1 * 6410227055316040172048594802736499645340904203114865286061639882304166550012815181003004028208274841031694443104578368537 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G008082P01LogY ^ 2) * q11EdgeS004G008082P01LogH1)) = N3.frac (6413610807169531884378130942752948633069441691522575728001264627845376722977317867746859100907986640281622366784083744812) (6410227055316040172048594802736499645340904203114865286061639882304166550012815181003004028208274841031694443104578368537) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6410227055316040172048594802736499645340904203114865286061639882304166550012815181003004028208274841031694443104578368537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6410227055316040172048594802736499645340904203114865286061639882304166550012815181003004028208274841031694443104578368537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6413610807169531884378130942752948633069441691522575728001264627845376722977317867746859100907986640281622366784083744812 : Int) * 6410227055316040172048594802736499645340904203114865286061639882304166550012815181003004028208274841031694443104578368537 = (6413610807169531884378130942752948633069441691522575728001264627845376722977317867746859100907986640281622366784083744812 : Int) * 6410227055316040172048594802736499645340904203114865286061639882304166550012815181003004028208274841031694443104578368537 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G008082P01LogY ^ 2) * q11EdgeS004G008082P01LogH1)) = q11EdgeS004G008082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P01LogY ^ 2) 0 5 q11EdgeS004G008082P01LogH1 q11EdgeS004G008082P01LogH0 q11EdgeS004G008082P01LogH1_exact hBridge32
theorem q11EdgeS004G008082P01LogP0_exact : (q11EdgeS004G008082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G008082P01LogP0 := by
  have hBridge1 : q11EdgeS004G008082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G008082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G008082P01LogP1_exact : (q11EdgeS004G008082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G008082P01LogP1 := by
  have hBridge1 : q11EdgeS004G008082P01LogP1 = N3.frac (1769107469948283340225) (1118202339314668211357121) := rfl
  have hBridge2 : q11EdgeS004G008082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G008082P01LogY = N3.frac (-42060759265) (1057450868511) := rfl
  have hInt4 : (1057450868511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1057450868511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1118202339314668211357121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-42060759265 : Int) * (-42060759265 : Int) * (1118202339314668211357121 : Int) = (1769107469948283340225 : Int) * 1057450868511 * 1057450868511 := rfl
  have hBridge8 : (q11EdgeS004G008082P01LogY * q11EdgeS004G008082P01LogY) = N3.frac (1769107469948283340225) (1118202339314668211357121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P01LogY ^ 2) = (q11EdgeS004G008082P01LogY * q11EdgeS004G008082P01LogY) := pow_two q11EdgeS004G008082P01LogY
  have hBridge10 : (q11EdgeS004G008082P01LogY ^ 2) = N3.frac (1769107469948283340225) (1118202339314668211357121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1118202339314668211357121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1118202339314668211357121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1769107469948283340225 : Int) * (1118202339314668211357121 : Int) = (1769107469948283340225 : Int) * 1 * 1118202339314668211357121 := rfl
  have hBridge15 : (q11EdgeS004G008082P01LogP0 * (q11EdgeS004G008082P01LogY ^ 2)) = N3.frac (1769107469948283340225) (1118202339314668211357121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1118202339314668211357121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1118202339314668211357121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1769107469948283340225 : Int) * 1118202339314668211357121 = (1769107469948283340225 : Int) * 1118202339314668211357121 := rfl
  have hBridge19 : (q11EdgeS004G008082P01LogP0 * (q11EdgeS004G008082P01LogY ^ 2)) = q11EdgeS004G008082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P01LogY ^ 2) 0 q11EdgeS004G008082P01LogP0 q11EdgeS004G008082P01LogP1 q11EdgeS004G008082P01LogP0_exact hBridge19
theorem q11EdgeS004G008082P01LogP2_exact : (q11EdgeS004G008082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G008082P01LogP2 := by
  have hBridge1 : q11EdgeS004G008082P01LogP2 = N3.frac (3129741240226816241739872574398283103050625) (1250376471648796380995974216250727773488597408641) := rfl
  have hBridge2 : q11EdgeS004G008082P01LogP1 = N3.frac (1769107469948283340225) (1118202339314668211357121) := rfl
  have hBridge3 : q11EdgeS004G008082P01LogY = N3.frac (-42060759265) (1057450868511) := rfl
  have hInt4 : (1057450868511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1057450868511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1118202339314668211357121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-42060759265 : Int) * (-42060759265 : Int) * (1118202339314668211357121 : Int) = (1769107469948283340225 : Int) * 1057450868511 * 1057450868511 := rfl
  have hBridge8 : (q11EdgeS004G008082P01LogY * q11EdgeS004G008082P01LogY) = N3.frac (1769107469948283340225) (1118202339314668211357121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P01LogY ^ 2) = (q11EdgeS004G008082P01LogY * q11EdgeS004G008082P01LogY) := pow_two q11EdgeS004G008082P01LogY
  have hBridge10 : (q11EdgeS004G008082P01LogY ^ 2) = N3.frac (1769107469948283340225) (1118202339314668211357121) := hBridge9.trans hBridge8
  have hInt11 : (1118202339314668211357121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1118202339314668211357121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1250376471648796380995974216250727773488597408641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1769107469948283340225 : Int) * (1769107469948283340225 : Int) * (1250376471648796380995974216250727773488597408641 : Int) = (3129741240226816241739872574398283103050625 : Int) * 1118202339314668211357121 * 1118202339314668211357121 := rfl
  have hBridge15 : (q11EdgeS004G008082P01LogP1 * (q11EdgeS004G008082P01LogY ^ 2)) = N3.frac (3129741240226816241739872574398283103050625) (1250376471648796380995974216250727773488597408641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1250376471648796380995974216250727773488597408641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1250376471648796380995974216250727773488597408641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3129741240226816241739872574398283103050625 : Int) * 1250376471648796380995974216250727773488597408641 = (3129741240226816241739872574398283103050625 : Int) * 1250376471648796380995974216250727773488597408641 := rfl
  have hBridge19 : (q11EdgeS004G008082P01LogP1 * (q11EdgeS004G008082P01LogY ^ 2)) = q11EdgeS004G008082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P01LogY ^ 2) 1 q11EdgeS004G008082P01LogP1 q11EdgeS004G008082P01LogP2 q11EdgeS004G008082P01LogP1_exact hBridge19
theorem q11EdgeS004G008082P01LogP3_exact : (q11EdgeS004G008082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G008082P01LogP3 := by
  have hBridge1 : q11EdgeS004G008082P01LogP3 = N3.frac (5536848607090465344674737568810628248799631093084149562273890625) (1398173895621705027621188191638223023974618756185051339971320806422282561) := rfl
  have hBridge2 : q11EdgeS004G008082P01LogP2 = N3.frac (3129741240226816241739872574398283103050625) (1250376471648796380995974216250727773488597408641) := rfl
  have hBridge3 : q11EdgeS004G008082P01LogY = N3.frac (-42060759265) (1057450868511) := rfl
  have hInt4 : (1057450868511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1057450868511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1118202339314668211357121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-42060759265 : Int) * (-42060759265 : Int) * (1118202339314668211357121 : Int) = (1769107469948283340225 : Int) * 1057450868511 * 1057450868511 := rfl
  have hBridge8 : (q11EdgeS004G008082P01LogY * q11EdgeS004G008082P01LogY) = N3.frac (1769107469948283340225) (1118202339314668211357121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P01LogY ^ 2) = (q11EdgeS004G008082P01LogY * q11EdgeS004G008082P01LogY) := pow_two q11EdgeS004G008082P01LogY
  have hBridge10 : (q11EdgeS004G008082P01LogY ^ 2) = N3.frac (1769107469948283340225) (1118202339314668211357121) := hBridge9.trans hBridge8
  have hInt11 : (1250376471648796380995974216250727773488597408641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1118202339314668211357121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1398173895621705027621188191638223023974618756185051339971320806422282561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3129741240226816241739872574398283103050625 : Int) * (1769107469948283340225 : Int) * (1398173895621705027621188191638223023974618756185051339971320806422282561 : Int) = (5536848607090465344674737568810628248799631093084149562273890625 : Int) * 1250376471648796380995974216250727773488597408641 * 1118202339314668211357121 := rfl
  have hBridge15 : (q11EdgeS004G008082P01LogP2 * (q11EdgeS004G008082P01LogY ^ 2)) = N3.frac (5536848607090465344674737568810628248799631093084149562273890625) (1398173895621705027621188191638223023974618756185051339971320806422282561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1398173895621705027621188191638223023974618756185051339971320806422282561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1398173895621705027621188191638223023974618756185051339971320806422282561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5536848607090465344674737568810628248799631093084149562273890625 : Int) * 1398173895621705027621188191638223023974618756185051339971320806422282561 = (5536848607090465344674737568810628248799631093084149562273890625 : Int) * 1398173895621705027621188191638223023974618756185051339971320806422282561 := rfl
  have hBridge19 : (q11EdgeS004G008082P01LogP2 * (q11EdgeS004G008082P01LogY ^ 2)) = q11EdgeS004G008082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P01LogY ^ 2) 2 q11EdgeS004G008082P01LogP2 q11EdgeS004G008082P01LogP3 q11EdgeS004G008082P01LogP2_exact hBridge19
theorem q11EdgeS004G008082P01LogP4_exact : (q11EdgeS004G008082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G008082P01LogP4 := by
  have hBridge1 : q11EdgeS004G008082P01LogP4 = N3.frac (9795280230776489891401622704395549939460855987472259755829425772293134773181312890625) (1563441320852893299955572155438625022338302916158532363151650233580252610474985200716700341466881) := rfl
  have hBridge2 : q11EdgeS004G008082P01LogP3 = N3.frac (5536848607090465344674737568810628248799631093084149562273890625) (1398173895621705027621188191638223023974618756185051339971320806422282561) := rfl
  have hBridge3 : q11EdgeS004G008082P01LogY = N3.frac (-42060759265) (1057450868511) := rfl
  have hInt4 : (1057450868511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1057450868511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1118202339314668211357121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-42060759265 : Int) * (-42060759265 : Int) * (1118202339314668211357121 : Int) = (1769107469948283340225 : Int) * 1057450868511 * 1057450868511 := rfl
  have hBridge8 : (q11EdgeS004G008082P01LogY * q11EdgeS004G008082P01LogY) = N3.frac (1769107469948283340225) (1118202339314668211357121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P01LogY ^ 2) = (q11EdgeS004G008082P01LogY * q11EdgeS004G008082P01LogY) := pow_two q11EdgeS004G008082P01LogY
  have hBridge10 : (q11EdgeS004G008082P01LogY ^ 2) = N3.frac (1769107469948283340225) (1118202339314668211357121) := hBridge9.trans hBridge8
  have hInt11 : (1398173895621705027621188191638223023974618756185051339971320806422282561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1118202339314668211357121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1563441320852893299955572155438625022338302916158532363151650233580252610474985200716700341466881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5536848607090465344674737568810628248799631093084149562273890625 : Int) * (1769107469948283340225 : Int) * (1563441320852893299955572155438625022338302916158532363151650233580252610474985200716700341466881 : Int) = (9795280230776489891401622704395549939460855987472259755829425772293134773181312890625 : Int) * 1398173895621705027621188191638223023974618756185051339971320806422282561 * 1118202339314668211357121 := rfl
  have hBridge15 : (q11EdgeS004G008082P01LogP3 * (q11EdgeS004G008082P01LogY ^ 2)) = N3.frac (9795280230776489891401622704395549939460855987472259755829425772293134773181312890625) (1563441320852893299955572155438625022338302916158532363151650233580252610474985200716700341466881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1563441320852893299955572155438625022338302916158532363151650233580252610474985200716700341466881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1563441320852893299955572155438625022338302916158532363151650233580252610474985200716700341466881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9795280230776489891401622704395549939460855987472259755829425772293134773181312890625 : Int) * 1563441320852893299955572155438625022338302916158532363151650233580252610474985200716700341466881 = (9795280230776489891401622704395549939460855987472259755829425772293134773181312890625 : Int) * 1563441320852893299955572155438625022338302916158532363151650233580252610474985200716700341466881 := rfl
  have hBridge19 : (q11EdgeS004G008082P01LogP3 * (q11EdgeS004G008082P01LogY ^ 2)) = q11EdgeS004G008082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P01LogY ^ 2) 3 q11EdgeS004G008082P01LogP3 q11EdgeS004G008082P01LogP4 q11EdgeS004G008082P01LogP3_exact hBridge19
theorem q11EdgeS004G008082P01LogP5_exact : (q11EdgeS004G008082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G008082P01LogP5 := by
  have hBridge1 : q11EdgeS004G008082P01LogP5 = N3.frac (17328903426503432992162248284685424813372108046788282215783838659531648771352515626579140715597725087890625) (1748243742358920046922344037109954448729337509940417805289538149719318150003495049364455644056802229372280302664885009601) := rfl
  have hBridge2 : q11EdgeS004G008082P01LogP4 = N3.frac (9795280230776489891401622704395549939460855987472259755829425772293134773181312890625) (1563441320852893299955572155438625022338302916158532363151650233580252610474985200716700341466881) := rfl
  have hBridge3 : q11EdgeS004G008082P01LogY = N3.frac (-42060759265) (1057450868511) := rfl
  have hInt4 : (1057450868511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1057450868511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1118202339314668211357121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-42060759265 : Int) * (-42060759265 : Int) * (1118202339314668211357121 : Int) = (1769107469948283340225 : Int) * 1057450868511 * 1057450868511 := rfl
  have hBridge8 : (q11EdgeS004G008082P01LogY * q11EdgeS004G008082P01LogY) = N3.frac (1769107469948283340225) (1118202339314668211357121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P01LogY ^ 2) = (q11EdgeS004G008082P01LogY * q11EdgeS004G008082P01LogY) := pow_two q11EdgeS004G008082P01LogY
  have hBridge10 : (q11EdgeS004G008082P01LogY ^ 2) = N3.frac (1769107469948283340225) (1118202339314668211357121) := hBridge9.trans hBridge8
  have hInt11 : (1563441320852893299955572155438625022338302916158532363151650233580252610474985200716700341466881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1118202339314668211357121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1748243742358920046922344037109954448729337509940417805289538149719318150003495049364455644056802229372280302664885009601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9795280230776489891401622704395549939460855987472259755829425772293134773181312890625 : Int) * (1769107469948283340225 : Int) * (1748243742358920046922344037109954448729337509940417805289538149719318150003495049364455644056802229372280302664885009601 : Int) = (17328903426503432992162248284685424813372108046788282215783838659531648771352515626579140715597725087890625 : Int) * 1563441320852893299955572155438625022338302916158532363151650233580252610474985200716700341466881 * 1118202339314668211357121 := rfl
  have hBridge15 : (q11EdgeS004G008082P01LogP4 * (q11EdgeS004G008082P01LogY ^ 2)) = N3.frac (17328903426503432992162248284685424813372108046788282215783838659531648771352515626579140715597725087890625) (1748243742358920046922344037109954448729337509940417805289538149719318150003495049364455644056802229372280302664885009601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1748243742358920046922344037109954448729337509940417805289538149719318150003495049364455644056802229372280302664885009601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1748243742358920046922344037109954448729337509940417805289538149719318150003495049364455644056802229372280302664885009601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17328903426503432992162248284685424813372108046788282215783838659531648771352515626579140715597725087890625 : Int) * 1748243742358920046922344037109954448729337509940417805289538149719318150003495049364455644056802229372280302664885009601 = (17328903426503432992162248284685424813372108046788282215783838659531648771352515626579140715597725087890625 : Int) * 1748243742358920046922344037109954448729337509940417805289538149719318150003495049364455644056802229372280302664885009601 := rfl
  have hBridge19 : (q11EdgeS004G008082P01LogP4 * (q11EdgeS004G008082P01LogY ^ 2)) = q11EdgeS004G008082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P01LogY ^ 2) 4 q11EdgeS004G008082P01LogP4 q11EdgeS004G008082P01LogP5 q11EdgeS004G008082P01LogP4_exact hBridge19
theorem q11EdgeS004G008082P01LogP6_exact : (q11EdgeS004G008082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G008082P01LogP6 := by
  have hBridge1 : q11EdgeS004G008082P01LogP6 = N3.frac (30656692497839626284296375130506506401321798777245751394081051505041850623917567057920053568894916600493293646334328574462890625) (1954890242397974505406915698231103804913462183085706840664823859516311002450294170341596812624335801772788840162098715687631669198850893324718721) := rfl
  have hBridge2 : q11EdgeS004G008082P01LogP5 = N3.frac (17328903426503432992162248284685424813372108046788282215783838659531648771352515626579140715597725087890625) (1748243742358920046922344037109954448729337509940417805289538149719318150003495049364455644056802229372280302664885009601) := rfl
  have hBridge3 : q11EdgeS004G008082P01LogY = N3.frac (-42060759265) (1057450868511) := rfl
  have hInt4 : (1057450868511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1057450868511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1118202339314668211357121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-42060759265 : Int) * (-42060759265 : Int) * (1118202339314668211357121 : Int) = (1769107469948283340225 : Int) * 1057450868511 * 1057450868511 := rfl
  have hBridge8 : (q11EdgeS004G008082P01LogY * q11EdgeS004G008082P01LogY) = N3.frac (1769107469948283340225) (1118202339314668211357121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P01LogY ^ 2) = (q11EdgeS004G008082P01LogY * q11EdgeS004G008082P01LogY) := pow_two q11EdgeS004G008082P01LogY
  have hBridge10 : (q11EdgeS004G008082P01LogY ^ 2) = N3.frac (1769107469948283340225) (1118202339314668211357121) := hBridge9.trans hBridge8
  have hInt11 : (1748243742358920046922344037109954448729337509940417805289538149719318150003495049364455644056802229372280302664885009601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1118202339314668211357121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1954890242397974505406915698231103804913462183085706840664823859516311002450294170341596812624335801772788840162098715687631669198850893324718721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17328903426503432992162248284685424813372108046788282215783838659531648771352515626579140715597725087890625 : Int) * (1769107469948283340225 : Int) * (1954890242397974505406915698231103804913462183085706840664823859516311002450294170341596812624335801772788840162098715687631669198850893324718721 : Int) = (30656692497839626284296375130506506401321798777245751394081051505041850623917567057920053568894916600493293646334328574462890625 : Int) * 1748243742358920046922344037109954448729337509940417805289538149719318150003495049364455644056802229372280302664885009601 * 1118202339314668211357121 := rfl
  have hBridge15 : (q11EdgeS004G008082P01LogP5 * (q11EdgeS004G008082P01LogY ^ 2)) = N3.frac (30656692497839626284296375130506506401321798777245751394081051505041850623917567057920053568894916600493293646334328574462890625) (1954890242397974505406915698231103804913462183085706840664823859516311002450294170341596812624335801772788840162098715687631669198850893324718721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1954890242397974505406915698231103804913462183085706840664823859516311002450294170341596812624335801772788840162098715687631669198850893324718721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1954890242397974505406915698231103804913462183085706840664823859516311002450294170341596812624335801772788840162098715687631669198850893324718721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30656692497839626284296375130506506401321798777245751394081051505041850623917567057920053568894916600493293646334328574462890625 : Int) * 1954890242397974505406915698231103804913462183085706840664823859516311002450294170341596812624335801772788840162098715687631669198850893324718721 = (30656692497839626284296375130506506401321798777245751394081051505041850623917567057920053568894916600493293646334328574462890625 : Int) * 1954890242397974505406915698231103804913462183085706840664823859516311002450294170341596812624335801772788840162098715687631669198850893324718721 := rfl
  have hBridge19 : (q11EdgeS004G008082P01LogP5 * (q11EdgeS004G008082P01LogY ^ 2)) = q11EdgeS004G008082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P01LogY ^ 2) 5 q11EdgeS004G008082P01LogP5 q11EdgeS004G008082P01LogP6 q11EdgeS004G008082P01LogP5_exact hBridge19
def q11EdgeS004G008082P01LogPositive : QI := ⟨((718366547293 : Rat) / 549755813888), ((359183273647 : Rat) / 274877906944)⟩
theorem q11EdgeS004G008082P01LogPositive_exact : logPos q11EdgeS004G008082P01LogArgument q11EdgeS004G008082P01LogK = q11EdgeS004G008082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G008082P01LogArgument q11EdgeS004G008082P01LogK q11EdgeS004G008082P01LogDown q11EdgeS004G008082P01LogUp q11EdgeS004G008082P01LogY q11EdgeS004G008082P01LogH0 q11EdgeS004G008082P01LogP6 q11EdgeS004G008082P01LogPositive
    q11EdgeS004G008082P01LogDown_exact q11EdgeS004G008082P01LogUp_exact q11EdgeS004G008082P01LogY_exact q11EdgeS004G008082P01LogH0_exact q11EdgeS004G008082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P01LogDown = N3.frac (507695054623) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G008082P01LogUp = N3.frac (1015390109247) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G008082P01LogY = N3.frac (-42060759265) (1057450868511) := rfl
  have hBridge7 : q11EdgeS004G008082P01LogH0 = N3.frac (6413610807169531884378130942752948633069441691522575728001264627845376722977317867746859100907986640281622366784083744812) (6410227055316040172048594802736499645340904203114865286061639882304166550012815181003004028208274841031694443104578368537) := rfl
  have hBridge8 : q11EdgeS004G008082P01LogP6 = N3.frac (30656692497839626284296375130506506401321798777245751394081051505041850623917567057920053568894916600493293646334328574462890625) (1954890242397974505406915698231103804913462183085706840664823859516311002450294170341596812624335801772788840162098715687631669198850893324718721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (507695054623 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 507695054622 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G008082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1057450868511 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057450868510 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-42060759265 : Int) * 1 < (0 : Int) * 1057450868511 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42060759264 rfl
  have hBridge16 : q11EdgeS004G008082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G008082P01LogY) = N3.frac (42060759265) (1057450868511) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-42060759265) (1057450868511))
  have hInt18 : (1057450868511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6410227055316040172048594802736499645340904203114865286061639882304166550012815181003004028208274841031694443104578368537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6778500166996656719522152440250832269445782624257864648240645556223456738185045931331752277728871773845955748138908871009914086438407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-42060759265 : Int) * (6413610807169531884378130942752948633069441691522575728001264627845376722977317867746859100907986640281622366784083744812 : Int) * (6778500166996656719522152440250832269445782624257864648240645556223456738185045931331752277728871773845955748138908871009914086438407 : Int) = (-269761340179760016631570379813779268824444605015085449008193311127364205988383560890683748603165168992721470172944878624137224683180 : Int) * 1057450868511 * 6410227055316040172048594802736499645340904203114865286061639882304166550012815181003004028208274841031694443104578368537 := rfl
  have hBridge22 : (q11EdgeS004G008082P01LogY * q11EdgeS004G008082P01LogH0) = N3.frac (-269761340179760016631570379813779268824444605015085449008193311127364205988383560890683748603165168992721470172944878624137224683180) (6778500166996656719522152440250832269445782624257864648240645556223456738185045931331752277728871773845955748138908871009914086438407) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6778500166996656719522152440250832269445782624257864648240645556223456738185045931331752277728871773845955748138908871009914086438407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6778500166996656719522152440250832269445782624257864648240645556223456738185045931331752277728871773845955748138908871009914086438407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-269761340179760016631570379813779268824444605015085449008193311127364205988383560890683748603165168992721470172944878624137224683180 : Int) * (6778500166996656719522152440250832269445782624257864648240645556223456738185045931331752277728871773845955748138908871009914086438407 : Int) = (-539522680359520033263140759627558537648889210030170898016386622254728411976767121781367497206330337985442940345889757248274449366360 : Int) * 1 * 6778500166996656719522152440250832269445782624257864648240645556223456738185045931331752277728871773845955748138908871009914086438407 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G008082P01LogY * q11EdgeS004G008082P01LogH0)) = N3.frac (-539522680359520033263140759627558537648889210030170898016386622254728411976767121781367497206330337985442940345889757248274449366360) (6778500166996656719522152440250832269445782624257864648240645556223456738185045931331752277728871773845955748138908871009914086438407) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1057450868511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1954890242397974505406915698231103804913462183085706840664823859516311002450294170341596812624335801772788840162098715687631669198850893324718721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2067200384667417456049778670560240704899937294699934792611351882892358121911848619535161727060193222759147092516019644928403769174993524709412023866231094431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42060759265 : Int) * (30656692497839626284296375130506506401321798777245751394081051505041850623917567057920053568894916600493293646334328574462890625 : Int) * (2067200384667417456049778670560240704899937294699934792611351882892358121911848619535161727060193222759147092516019644928403769174993524709412023866231094431 : Int) = (1289443763012764053721356284276367123262177656166504909130481253251631212842686839227669684777193179215600604305422243875894269254150390625 : Int) * 1057450868511 * 1954890242397974505406915698231103804913462183085706840664823859516311002450294170341596812624335801772788840162098715687631669198850893324718721 := rfl
  have hBridge32 : ((-q11EdgeS004G008082P01LogY) * q11EdgeS004G008082P01LogP6) = N3.frac (1289443763012764053721356284276367123262177656166504909130481253251631212842686839227669684777193179215600604305422243875894269254150390625) (2067200384667417456049778670560240704899937294699934792611351882892358121911848619535161727060193222759147092516019644928403769174993524709412023866231094431) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1057450868511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1057450868511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1118202339314668211357121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-42060759265 : Int) * (-42060759265 : Int) * (1118202339314668211357121 : Int) = (1769107469948283340225 : Int) * 1057450868511 * 1057450868511 := rfl
  have hBridge37 : (q11EdgeS004G008082P01LogY * q11EdgeS004G008082P01LogY) = N3.frac (1769107469948283340225) (1118202339314668211357121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G008082P01LogY ^ 2) = (q11EdgeS004G008082P01LogY * q11EdgeS004G008082P01LogY) := pow_two q11EdgeS004G008082P01LogY
  have hBridge39 : (q11EdgeS004G008082P01LogY ^ 2) = N3.frac (1769107469948283340225) (1118202339314668211357121) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1118202339314668211357121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1118202339314668211357121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1118202339314668211357121 - (1769107469948283340225 : Int) * 1) * (1118202339314668211357121 : Int) = (1116433231844719928016896 : Int) * 1 * 1118202339314668211357121 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G008082P01LogY ^ 2)) = N3.frac (1116433231844719928016896) (1118202339314668211357121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2067200384667417456049778670560240704899937294699934792611351882892358121911848619535161727060193222759147092516019644928403769174993524709412023866231094431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1118202339314668211357121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2063929867772741236555066582942040573640864899656544445460170765320560987151979321847868373588021523819715870996356174861676487380033162228192030694316179456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1116433231844719928016896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1289443763012764053721356284276367123262177656166504909130481253251631212842686839227669684777193179215600604305422243875894269254150390625 : Int) * 1118202339314668211357121 * (2063929867772741236555066582942040573640864899656544445460170765320560987151979321847868373588021523819715870996356174861676487380033162228192030694316179456 : Int) = (1289443763012764053721356284276367123262177656166504909130481253251631212842686839227669684777193179215600604305422243875894269254150390625 : Int) * 2067200384667417456049778670560240704899937294699934792611351882892358121911848619535161727060193222759147092516019644928403769174993524709412023866231094431 * (1116433231844719928016896 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G008082P01LogY) * q11EdgeS004G008082P01LogP6) / ((1 : Rat) - (q11EdgeS004G008082P01LogY ^ 2))) = N3.frac (1289443763012764053721356284276367123262177656166504909130481253251631212842686839227669684777193179215600604305422243875894269254150390625) (2063929867772741236555066582942040573640864899656544445460170765320560987151979321847868373588021523819715870996356174861676487380033162228192030694316179456) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2063929867772741236555066582942040573640864899656544445460170765320560987151979321847868373588021523819715870996356174861676487380033162228192030694316179456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1031964933886370618277533291471020286820432449828272222730085382660280493575989660923934186794010761909857935498178087430838243690016581114096015347158089728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1289443763012764053721356284276367123262177656166504909130481253251631212842686839227669684777193179215600604305422243875894269254150390625 : Int) * (1031964933886370618277533291471020286820432449828272222730085382660280493575989660923934186794010761909857935498178087430838243690016581114096015347158089728 : Int) = (1289443763012764053721356284276367123262177656166504909130481253251631212842686839227669684777193179215600604305422243875894269254150390625 : Int) * 1 * 2063929867772741236555066582942040573640864899656544445460170765320560987151979321847868373588021523819715870996356174861676487380033162228192030694316179456 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G008082P01LogY) * q11EdgeS004G008082P01LogP6) / ((1 : Rat) - (q11EdgeS004G008082P01LogY ^ 2)))) = N3.frac (1289443763012764053721356284276367123262177656166504909130481253251631212842686839227669684777193179215600604305422243875894269254150390625) (1031964933886370618277533291471020286820432449828272222730085382660280493575989660923934186794010761909857935498178087430838243690016581114096015347158089728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G008082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G008082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G008082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G008082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1015390109247 : Int) * 549755813888 - (507695054623 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G008082P01LogUp - q11EdgeS004G008082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1015390109246 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (507695054623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1015390109246 : Int) = (1 : Int) * 1099511627776 * (507695054623 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G008082P01LogUp - q11EdgeS004G008082P01LogDown) / q11EdgeS004G008082P01LogDown) = N3.frac (1) (1015390109246) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6778500166996656719522152440250832269445782624257864648240645556223456738185045931331752277728871773845955748138908871009914086438407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1031964933886370618277533291471020286820432449828272222730085382660280493575989660923934186794010761909857935498178087430838243690016581114096015347158089728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (11351614272750076801052866206181223155024756948110994450030939209263085429335886270163276054734118381008437290479958961739220680590182392255056168818738987008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-539522680359520033263140759627558537648889210030170898016386622254728411976767121781367497206330337985442940345889757248274449366360 : Int) * 1031964933886370618277533291471020286820432449828272222730085382660280493575989660923934186794010761909857935498178087430838243690016581114096015347158089728 - (1289443763012764053721356284276367123262177656166504909130481253251631212842686839227669684777193179215600604305422243875894269254150390625 : Int) * 6778500166996656719522152440250832269445782624257864648240645556223456738185045931331752277728871773845955748138908871009914086438407) * (11351614272750076801052866206181223155024756948110994450030939209263085429335886270163276054734118381008437290479958961739220680590182392255056168818738987008 : Int) = (-903511574530957142276839788088517370191101785032403628359030935614239246247468983116634655075250672746915996053993684764887218519067515395764126673515324715 : Int) * 6778500166996656719522152440250832269445782624257864648240645556223456738185045931331752277728871773845955748138908871009914086438407 * 1031964933886370618277533291471020286820432449828272222730085382660280493575989660923934186794010761909857935498178087430838243690016581114096015347158089728 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G008082P01LogY * q11EdgeS004G008082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G008082P01LogY) * q11EdgeS004G008082P01LogP6) / ((1 : Rat) - (q11EdgeS004G008082P01LogY ^ 2))))) = N3.frac (-903511574530957142276839788088517370191101785032403628359030935614239246247468983116634655075250672746915996053993684764887218519067515395764126673515324715) (11351614272750076801052866206181223155024756948110994450030939209263085429335886270163276054734118381008437290479958961739220680590182392255056168818738987008) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G008082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (11351614272750076801052866206181223155024756948110994450030939209263085429335886270163276054734118381008437290479958961739220680590182392255056168818738987008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5412871490836180115248139479723559930336359476142403817191571812278311457317298064309728648535784903053492207756022911901102390570727535369422993096704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-903511574530957142276839788088517370191101785032403628359030935614239246247468983116634655075250672746915996053993684764887218519067515395764126673515324715 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 11351614272750076801052866206181223155024756948110994450030939209263085429335886270163276054734118381008437290479958961739220680590182392255056168818738987008) * (5412871490836180115248139479723559930336359476142403817191571812278311457317298064309728648535784903053492207756022911901102390570727535369422993096704000000000000000000000 : Int) = (7073005333609839605934401067317595894771013387458994677982628210856592103074512512866652236682273993289173899265770028656260328443300143849257437348630798792910792262988761 : Int) * 11351614272750076801052866206181223155024756948110994450030939209263085429335886270163276054734118381008437290479958961739220680590182392255056168818738987008 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G008082P01LogY * q11EdgeS004G008082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G008082P01LogY) * q11EdgeS004G008082P01LogP6) / ((1 : Rat) - (q11EdgeS004G008082P01LogY ^ 2))))) + ((q11EdgeS004G008082P01LogK : Rat) * L2.lo)) = N3.frac (7073005333609839605934401067317595894771013387458994677982628210856592103074512512866652236682273993289173899265770028656260328443300143849257437348630798792910792262988761) (5412871490836180115248139479723559930336359476142403817191571812278311457317298064309728648535784903053492207756022911901102390570727535369422993096704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6778500166996656719522152440250832269445782624257864648240645556223456738185045931331752277728871773845955748138908871009914086438407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1031964933886370618277533291471020286820432449828272222730085382660280493575989660923934186794010761909857935498178087430838243690016581114096015347158089728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (11351614272750076801052866206181223155024756948110994450030939209263085429335886270163276054734118381008437290479958961739220680590182392255056168818738987008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-539522680359520033263140759627558537648889210030170898016386622254728411976767121781367497206330337985442940345889757248274449366360 : Int) * 1031964933886370618277533291471020286820432449828272222730085382660280493575989660923934186794010761909857935498178087430838243690016581114096015347158089728 + (1289443763012764053721356284276367123262177656166504909130481253251631212842686839227669684777193179215600604305422243875894269254150390625 : Int) * 6778500166996656719522152440250832269445782624257864648240645556223456738185045931331752277728871773845955748138908871009914086438407) * (11351614272750076801052866206181223155024756948110994450030939209263085429335886270163276054734118381008437290479958961739220680590182392255056168818738987008 : Int) = (-903511574530957113909077001807708188321263530952326916591122499951131245376881411580747972536140209738182930955743742021673923799778150126090203082206730965 : Int) * 6778500166996656719522152440250832269445782624257864648240645556223456738185045931331752277728871773845955748138908871009914086438407 * 1031964933886370618277533291471020286820432449828272222730085382660280493575989660923934186794010761909857935498178087430838243690016581114096015347158089728 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G008082P01LogY * q11EdgeS004G008082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082P01LogY) * q11EdgeS004G008082P01LogP6) / ((1 : Rat) - (q11EdgeS004G008082P01LogY ^ 2))))) = N3.frac (-903511574530957113909077001807708188321263530952326916591122499951131245376881411580747972536140209738182930955743742021673923799778150126090203082206730965) (11351614272750076801052866206181223155024756948110994450030939209263085429335886270163276054734118381008437290479958961739220680590182392255056168818738987008) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (11351614272750076801052866206181223155024756948110994450030939209263085429335886270163276054734118381008437290479958961739220680590182392255056168818738987008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1015390109246 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (11351614272750076801052866206181223155024756948110994450030939209263085429335886270163276054734118381008437290479958961739220680590182392255056168818738987008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-903511574530957113909077001807708188321263530952326916591122499951131245376881411580747972536140209738182930955743742021673923799778150126090203082206730965 : Int) * 1015390109246 + (1 : Int) * 11351614272750076801052866206181223155024756948110994450030939209263085429335886270163276054734118381008437290479958961739220680590182392255056168818738987008) * (11351614272750076801052866206181223155024756948110994450030939209263085429335886270163276054734118381008437290479958961739220680590182392255056168818738987008 : Int) = (-903511574519777554280335429013460653161556426196851295567258467336095808601748940812654939574350358438642829801063720998907910436791194544769495811805141717 : Int) * 11351614272750076801052866206181223155024756948110994450030939209263085429335886270163276054734118381008437290479958961739220680590182392255056168818738987008 * 1015390109246 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G008082P01LogY * q11EdgeS004G008082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082P01LogY) * q11EdgeS004G008082P01LogP6) / ((1 : Rat) - (q11EdgeS004G008082P01LogY ^ 2))))) + ((q11EdgeS004G008082P01LogUp - q11EdgeS004G008082P01LogDown) / q11EdgeS004G008082P01LogDown)) = N3.frac (-903511574519777554280335429013460653161556426196851295567258467336095808601748940812654939574350358438642829801063720998907910436791194544769495811805141717) (11351614272750076801052866206181223155024756948110994450030939209263085429335886270163276054734118381008437290479958961739220680590182392255056168818738987008) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G008082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (11351614272750076801052866206181223155024756948110994450030939209263085429335886270163276054734118381008437290479958961739220680590182392255056168818738987008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5412871490836180115248139479723559930336359476142403817191571812278311457317298064309728648535784903053492207756022911901102390570727535369422993096704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-903511574519777554280335429013460653161556426196851295567258467336095808601748940812654939574350358438642829801063720998907910436791194544769495811805141717 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 11351614272750076801052866206181223155024756948110994450030939209263085429335886270163276054734118381008437290479958961739220680590182392255056168818738987008) * (5412871490836180115248139479723559930336359476142403817191571812278311457317298064309728648535784903053492207756022911901102390570727535369422993096704000000000000000000000 : Int) = (7073005333615170448915361716627019756575809173004303162585471486963600763651228898098865202819002321444977445390418218452706262101535807632556441055987512937860758854650919 : Int) * 11351614272750076801052866206181223155024756948110994450030939209263085429335886270163276054734118381008437290479958961739220680590182392255056168818738987008 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G008082P01LogY * q11EdgeS004G008082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082P01LogY) * q11EdgeS004G008082P01LogP6) / ((1 : Rat) - (q11EdgeS004G008082P01LogY ^ 2))))) + ((q11EdgeS004G008082P01LogUp - q11EdgeS004G008082P01LogDown) / q11EdgeS004G008082P01LogDown)) + ((q11EdgeS004G008082P01LogK : Rat) * L2.hi)) = N3.frac (7073005333615170448915361716627019756575809173004303162585471486963600763651228898098865202819002321444977445390418218452706262101535807632556441055987512937860758854650919) (5412871490836180115248139479723559930336359476142403817191571812278311457317298064309728648535784903053492207756022911901102390570727535369422993096704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5412871490836180115248139479723559930336359476142403817191571812278311457317298064309728648535784903053492207756022911901102390570727535369422993096704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1436733094586 : Int) * 5412871490836180115248139479723559930336359476142403817191571812278311457317298064309728648535784903053492207756022911901102390570727535369422993096704000000000000000000000 ≤ (7073005333609839605934401067317595894771013387458994677982628210856592103074512512866652236682273993289173899265770028656260328443300143849257437348630798792910792262988761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 284269459470147019811357702063806394725348950694494517483447389303325595828863585480494562107433916491826350329273709981534688280133715017334108795937130236559285903425536 rfl
  have hInt115 : (7073005333609839605934401067317595894771013387458994677982628210856592103074512512866652236682273993289173899265770028656260328443300143849257437348630798792910792262988761 : Int) * 1099511627776 < ((1436733094586 : Int)+1) * 5412871490836180115248139479723559930336359476142403817191571812278311457317298064309728648535784903053492207756022911901102390570727535369422993096704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5128602031366033095436781777659753535611010525447909299708124422974985861488434478829234086428350986561665857426749201919567702290593820352088884300766869763440714096574463 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G008082P01LogY * q11EdgeS004G008082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G008082P01LogY) * q11EdgeS004G008082P01LogP6) / ((1 : Rat) - (q11EdgeS004G008082P01LogY ^ 2))))) + ((q11EdgeS004G008082P01LogK : Rat) * L2.lo))) = N3.frac (1436733094586) 1099511627776 := root129_rdn_cert (1436733094586 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5412871490836180115248139479723559930336359476142403817191571812278311457317298064309728648535784903053492207756022911901102390570727535369422993096704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1436733094588 : Int)-1) * 5412871490836180115248139479723559930336359476142403817191571812278311457317298064309728648535784903053492207756022911901102390570727535369422993096704000000000000000000000 < (7073005333615170448915361716627019756575809173004303162585471486963600763651228898098865202819002321444977445390418218452706262101535807632556441055987512937860758854650919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 732721812048274602969738812067333792575733180288134090525576329859925790272731668858096183250298154223361900995313414223233452300344269242750631495894907511837337944326143 rfl
  have hInt119 : (7073005333615170448915361716627019756575809173004303162585471486963600763651228898098865202819002321444977445390418218452706262101535807632556441055987512937860758854650919 : Int) * 1099511627776 ≤ (1436733094588 : Int) * 5412871490836180115248139479723559930336359476142403817191571812278311457317298064309728648535784903053492207756022911901102390570727535369422993096704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4680149678787905512278400667656226137760626295854269726665995482418385667044566395451632465285486748830130306760709497677868938270383266126672361600809092488162662055673856 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G008082P01LogY * q11EdgeS004G008082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082P01LogY) * q11EdgeS004G008082P01LogP6) / ((1 : Rat) - (q11EdgeS004G008082P01LogY ^ 2))))) + ((q11EdgeS004G008082P01LogUp - q11EdgeS004G008082P01LogDown) / q11EdgeS004G008082P01LogDown)) + ((q11EdgeS004G008082P01LogK : Rat) * L2.hi))) = N3.frac (1436733094588) 1099511627776 := root129_rup_cert (1436733094588 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G008082P01LogPositive.lo = N3.frac (718366547293) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G008082P01LogPositive.hi = N3.frac (359183273647) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1436733094586 : Int) * 549755813888 = (718366547293 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G008082P01LogY * q11EdgeS004G008082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G008082P01LogY) * q11EdgeS004G008082P01LogP6) / ((1 : Rat) - (q11EdgeS004G008082P01LogY ^ 2))))) + ((q11EdgeS004G008082P01LogK : Rat) * L2.lo))) = q11EdgeS004G008082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1436733094588 : Int) * 274877906944 = (359183273647 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G008082P01LogY * q11EdgeS004G008082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082P01LogY) * q11EdgeS004G008082P01LogP6) / ((1 : Rat) - (q11EdgeS004G008082P01LogY ^ 2))))) + ((q11EdgeS004G008082P01LogUp - q11EdgeS004G008082P01LogDown) / q11EdgeS004G008082P01LogDown)) + ((q11EdgeS004G008082P01LogK : Rat) * L2.hi))) = q11EdgeS004G008082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G008082P01LogValue : QI := ⟨((718366547293 : Rat) / 549755813888), ((359183273647 : Rat) / 274877906944)⟩
theorem q11EdgeS004G008082P01LogValue_exact : logI q11EdgeS004G008082P01LogArgument = q11EdgeS004G008082P01LogValue := by
  refine q11LogI082_exact q11EdgeS004G008082P01LogArgument q11EdgeS004G008082P01LogK q11EdgeS004G008082P01LogPositive q11EdgeS004G008082P01LogValue q11EdgeS004G008082P01LogK_exact q11EdgeS004G008082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P01LogArgument = N3.frac (6746823796275493169641177314006203780129) (1826443636542094389660469039779006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1826443636542094389660469039779006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1826443636542094389660469039779006249999 rfl
  have hInt7 : (0 : Int) * 1826443636542094389660469039779006250000 < (6746823796275493169641177314006203780129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6746823796275493169641177314006203780128 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G008082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G008082P01LogPositive.lo = N3.frac (718366547293) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G008082P01LogPositive.hi = N3.frac (359183273647) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G008082P01LogValue.lo = N3.frac (718366547293) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G008082P01LogValue.hi = N3.frac (359183273647) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (718366547293 : Int) * 549755813888 = (718366547293 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G008082P01LogPositive.lo = q11EdgeS004G008082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (359183273647 : Int) * 274877906944 = (359183273647 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G008082P01LogPositive.hi = q11EdgeS004G008082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G008082P01AtanMagnitude : Rat := ((77421761383676566127 : Rat) / 27435281309375000000)
def q11EdgeS004G008082P01AtanReduced : Rat := ((27435281309375000000 : Rat) / 77421761383676566127)
def q11EdgeS004G008082P01AtanRatio : Rat := ((32319363853823433873 : Rat) / 337122326844081264508)
def q11EdgeS004G008082P01AtanDown : Rat := ((105408374141 : Rat) / 1099511627776)
def q11EdgeS004G008082P01AtanUp : Rat := ((52704187071 : Rat) / 549755813888)
def q11EdgeS004G008082P01AtanIndex : Nat := 1
theorem q11EdgeS004G008082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G008082P01AtanArgument = q11EdgeS004G008082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G008082P01AtanArgument = N3.frac (77421761383676566127) (27435281309375000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27435281309375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27435281309374999999 rfl
  have hInt5 : (0 : Int) * 27435281309375000000 ≤ (77421761383676566127 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77421761383676566127 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G008082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G008082P01AtanMagnitude = N3.frac (77421761383676566127) (27435281309375000000) := rfl
  have hInt8 : (27435281309375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27435281309375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (77421761383676566127 : Int) * 27435281309375000000 = (77421761383676566127 : Int) * 27435281309375000000 := rfl
  have hBridge11 : q11EdgeS004G008082P01AtanArgument = q11EdgeS004G008082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G008082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G008082P01AtanMagnitude = q11EdgeS004G008082P01AtanReduced := by
  have hBridge1 : q11EdgeS004G008082P01AtanMagnitude = N3.frac (77421761383676566127) (27435281309375000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27435281309375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27435281309374999999 rfl
  have hInt5 : (1 : Int) * 27435281309375000000 < (77421761383676566127 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49986480074301566126 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G008082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (27435281309375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (77421761383676566127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (77421761383676566127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 27435281309375000000 * (77421761383676566127 : Int) = (27435281309375000000 : Int) * 1 * (77421761383676566127 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G008082P01AtanMagnitude) = N3.frac (27435281309375000000) (77421761383676566127) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G008082P01AtanReduced = N3.frac (27435281309375000000) (77421761383676566127) := rfl
  have hInt14 : (77421761383676566127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (77421761383676566127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (27435281309375000000 : Int) * 77421761383676566127 = (27435281309375000000 : Int) * 77421761383676566127 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G008082P01AtanMagnitude) = q11EdgeS004G008082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G008082P01AtanIndex_exact : atIdx q11EdgeS004G008082P01AtanReduced = q11EdgeS004G008082P01AtanIndex := by
  have hBridge1 : q11EdgeS004G008082P01AtanReduced = N3.frac (27435281309375000000) (77421761383676566127) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (77421761383676566127 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77421761383676566126 rfl
  have hInt12 : (1 : Int) * 77421761383676566127 ≤ (27435281309375000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 142060489091323433873 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G008082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (77421761383676566127 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77421761383676566126 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (27435281309375000000 : Int) * 8 < (3 : Int) * 77421761383676566127 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12783033676029698380 rfl
  have hBridge25 : q11EdgeS004G008082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G008082P01AtanIndex]
theorem q11EdgeS004G008082P01AtanRatio_exact : (q11EdgeS004G008082P01AtanReduced - (q11EdgeS004G008082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G008082P01AtanReduced * ((q11EdgeS004G008082P01AtanIndex : Rat) / 4)) = q11EdgeS004G008082P01AtanRatio := by
  have hBridge1 : q11EdgeS004G008082P01AtanReduced = N3.frac (27435281309375000000) (77421761383676566127) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G008082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G008082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G008082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G008082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (77421761383676566127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (309687045534706264508 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((27435281309375000000 : Int) * 4 - (1 : Int) * 77421761383676566127) * (309687045534706264508 : Int) = (32319363853823433873 : Int) * 77421761383676566127 * 4 := rfl
  have hBridge16 : (q11EdgeS004G008082P01AtanReduced - ((q11EdgeS004G008082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (32319363853823433873) (309687045534706264508) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (77421761383676566127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (77421761383676566127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27435281309375000000 : Int) * (1 : Int) * (77421761383676566127 : Int) = (6858820327343750000 : Int) * 77421761383676566127 * 4 := rfl
  have hBridge22 : (q11EdgeS004G008082P01AtanReduced * ((q11EdgeS004G008082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (6858820327343750000) (77421761383676566127) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (77421761383676566127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77421761383676566127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 77421761383676566127 + (6858820327343750000 : Int) * 1) * (77421761383676566127 : Int) = (84280581711020316127 : Int) * 1 * 77421761383676566127 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G008082P01AtanReduced * ((q11EdgeS004G008082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (84280581711020316127) (77421761383676566127) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (309687045534706264508 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (77421761383676566127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (337122326844081264508 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (84280581711020316127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (32319363853823433873 : Int) * 77421761383676566127 * (337122326844081264508 : Int) = (32319363853823433873 : Int) * 309687045534706264508 * (84280581711020316127 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G008082P01AtanReduced - ((q11EdgeS004G008082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G008082P01AtanReduced * ((q11EdgeS004G008082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (32319363853823433873) (337122326844081264508) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G008082P01AtanRatio = N3.frac (32319363853823433873) (337122326844081264508) := rfl
  have hInt35 : (337122326844081264508 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (337122326844081264508 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (32319363853823433873 : Int) * 337122326844081264508 = (32319363853823433873 : Int) * 337122326844081264508 := rfl
  have hBridge38 : ((q11EdgeS004G008082P01AtanReduced - ((q11EdgeS004G008082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G008082P01AtanReduced * ((q11EdgeS004G008082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G008082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G008082P01AtanDown_exact : rdn q11EdgeS004G008082P01AtanRatio = q11EdgeS004G008082P01AtanDown := by
  have hBridge1 : q11EdgeS004G008082P01AtanRatio = N3.frac (32319363853823433873) (337122326844081264508) := rfl
  have hInt2 : 0 < (337122326844081264508 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (105408374141 : Int) * 337122326844081264508 ≤ (32319363853823433873 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 336814598328477768820 rfl
  have hInt4 : (32319363853823433873 : Int) * 1099511627776 < ((105408374141 : Int)+1) * 337122326844081264508 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 307728515603495687 rfl
  have hBridge5 : (rdn q11EdgeS004G008082P01AtanRatio) = N3.frac (105408374141) 1099511627776 := root129_rdn_cert (105408374141 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G008082P01AtanDown = N3.frac (105408374141) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (105408374141 : Int) * 1099511627776 = (105408374141 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G008082P01AtanRatio) = q11EdgeS004G008082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G008082P01AtanUp_exact : rup q11EdgeS004G008082P01AtanRatio = q11EdgeS004G008082P01AtanUp := by
  have hBridge1 : q11EdgeS004G008082P01AtanRatio = N3.frac (32319363853823433873) (337122326844081264508) := rfl
  have hInt2 : 0 < (337122326844081264508 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((105408374142 : Int)-1) * 337122326844081264508 < (32319363853823433873 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 336814598328477768819 rfl
  have hInt4 : (32319363853823433873 : Int) * 1099511627776 ≤ (105408374142 : Int) * 337122326844081264508 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 307728515603495688 rfl
  have hBridge5 : (rup q11EdgeS004G008082P01AtanRatio) = N3.frac (105408374142) 1099511627776 := root129_rup_cert (105408374142 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G008082P01AtanUp = N3.frac (52704187071) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (105408374142 : Int) * 549755813888 = (52704187071 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G008082P01AtanRatio) = q11EdgeS004G008082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G008082P01AtanH0 : Rat := ((1274319232213575908044085046599909429520982161482537190165320230701284275993177848422496389404201895156511417062976241702219 : Rat) / (495 * 2 ^ 400))
def q11EdgeS004G008082P01AtanH1 : Rat := ((350507029847179486241943072806640806332895332466024346033876868590072497633188443974518690622041421 : Rat) / (495 * 2 ^ 320))
def q11EdgeS004G008082P01AtanH2 : Rat := ((173777702653155748223290852659863009820344139193407615577179120268211361499 : Rat) / (495 * 2 ^ 240))
def q11EdgeS004G008082P01AtanH3 : Rat := ((143662153705250069677977909020884682404153438889455 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G008082P01AtanH4 : Rat := ((13198185687709479584377007 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G008082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G008082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G008082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G008082P01AtanP1 : Rat := ((11110925339049037487881 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G008082P01AtanP2 : Rat := ((123452661889921968654318221308535679221870161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G008082P01AtanP3 : Rat := ((1371673309165787438665332296000340606907587769154608140530193018841 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G008082P01AtanP4 : Rat := ((15240559727707392017429457416228606065200109982949521217349457429907924597175006342165921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G008082P01AtanP5 : Rat := ((169336721259874361107010395946964702105301703957788466740894967239196302229314181044036866961512278490328703401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G008082P01AtanP6 : Rat := ((1881487667077821890196907262897920648795773641842691969007047340708929276957875103452972707408727110628760224707088568707732980983281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G008082P01AtanH6_exact : hsum (-q11EdgeS004G008082P01AtanDown ^ 2) 6 0 = q11EdgeS004G008082P01AtanH6 := by
  have hBridge1 : q11EdgeS004G008082P01AtanDown = N3.frac (105408374141) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105408374141 : Int) * (105408374141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11110925339049037487881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082P01AtanDown * q11EdgeS004G008082P01AtanDown) = N3.frac (11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P01AtanDown ^ 2) = (q11EdgeS004G008082P01AtanDown * q11EdgeS004G008082P01AtanDown) := pow_two q11EdgeS004G008082P01AtanDown
  have hBridge8 : (q11EdgeS004G008082P01AtanDown ^ 2) = N3.frac (11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P01AtanDown ^ 2)) = N3.frac (-11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G008082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G008082P01AtanH5_exact : hsum (-q11EdgeS004G008082P01AtanDown ^ 2) 5 1 = q11EdgeS004G008082P01AtanH5 := by
  have hBridge1 : q11EdgeS004G008082P01AtanDown = N3.frac (105408374141) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105408374141 : Int) * (105408374141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11110925339049037487881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082P01AtanDown * q11EdgeS004G008082P01AtanDown) = N3.frac (11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P01AtanDown ^ 2) = (q11EdgeS004G008082P01AtanDown * q11EdgeS004G008082P01AtanDown) := pow_two q11EdgeS004G008082P01AtanDown
  have hBridge8 : (q11EdgeS004G008082P01AtanDown ^ 2) = N3.frac (11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P01AtanDown ^ 2)) = N3.frac (-11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11110925339049037487881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P01AtanDown ^ 2)) * q11EdgeS004G008082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G008082P01AtanDown ^ 2)) * q11EdgeS004G008082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G008082P01AtanDown ^ 2)) * q11EdgeS004G008082P01AtanH6)) = q11EdgeS004G008082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P01AtanDown ^ 2) 5 0 q11EdgeS004G008082P01AtanH6 q11EdgeS004G008082P01AtanH5 q11EdgeS004G008082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ed339d8c392aecdd : q11EdgeS004G008082P01AtanH4 = N3.frac (13198185687709479584377007) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G008082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P01AtanH4_exact : hsum (-q11EdgeS004G008082P01AtanDown ^ 2) 4 2 = q11EdgeS004G008082P01AtanH4 := by
  have hBridge1 : q11EdgeS004G008082P01AtanDown = N3.frac (105408374141) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105408374141 : Int) * (105408374141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11110925339049037487881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082P01AtanDown * q11EdgeS004G008082P01AtanDown) = N3.frac (11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P01AtanDown ^ 2) = (q11EdgeS004G008082P01AtanDown * q11EdgeS004G008082P01AtanDown) := pow_two q11EdgeS004G008082P01AtanDown
  have hBridge8 : (q11EdgeS004G008082P01AtanDown ^ 2) = N3.frac (11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P01AtanDown ^ 2)) = N3.frac (-11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P01AtanH4 = N3.frac (13198185687709479584377007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ed339d8c392aecdd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11110925339049037487881 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11110925339049037487881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P01AtanDown ^ 2)) * q11EdgeS004G008082P01AtanH5) = N3.frac (-11110925339049037487881) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11110925339049037487881 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13198185687709479584377007 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G008082P01AtanDown ^ 2)) * q11EdgeS004G008082P01AtanH5)) = N3.frac (13198185687709479584377007) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13198185687709479584377007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13198185687709479584377007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G008082P01AtanDown ^ 2)) * q11EdgeS004G008082P01AtanH5)) = q11EdgeS004G008082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P01AtanDown ^ 2) 4 1 q11EdgeS004G008082P01AtanH5 q11EdgeS004G008082P01AtanH4 q11EdgeS004G008082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ab1d22436c1b2bcc : q11EdgeS004G008082P01AtanH3 = N3.frac (143662153705250069677977909020884682404153438889455) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G008082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P01AtanH3_exact : hsum (-q11EdgeS004G008082P01AtanDown ^ 2) 3 3 = q11EdgeS004G008082P01AtanH3 := by
  have hBridge1 : q11EdgeS004G008082P01AtanDown = N3.frac (105408374141) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105408374141 : Int) * (105408374141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11110925339049037487881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082P01AtanDown * q11EdgeS004G008082P01AtanDown) = N3.frac (11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P01AtanDown ^ 2) = (q11EdgeS004G008082P01AtanDown * q11EdgeS004G008082P01AtanDown) := pow_two q11EdgeS004G008082P01AtanDown
  have hBridge8 : (q11EdgeS004G008082P01AtanDown ^ 2) = N3.frac (11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P01AtanDown ^ 2)) = N3.frac (-11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P01AtanH3 = N3.frac (143662153705250069677977909020884682404153438889455) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ab1d22436c1b2bcc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P01AtanH4 = N3.frac (13198185687709479584377007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ed339d8c392aecdd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11110925339049037487881 : Int) * (13198185687709479584377007 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-146644055787045603455269916861048077397697552167 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P01AtanDown ^ 2)) * q11EdgeS004G008082P01AtanH4) = N3.frac (-146644055787045603455269916861048077397697552167) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-146644055787045603455269916861048077397697552167 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143662153705250069677977909020884682404153438889455 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G008082P01AtanDown ^ 2)) * q11EdgeS004G008082P01AtanH4)) = N3.frac (143662153705250069677977909020884682404153438889455) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143662153705250069677977909020884682404153438889455 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143662153705250069677977909020884682404153438889455 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G008082P01AtanDown ^ 2)) * q11EdgeS004G008082P01AtanH4)) = q11EdgeS004G008082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P01AtanDown ^ 2) 3 2 q11EdgeS004G008082P01AtanH4 q11EdgeS004G008082P01AtanH3 q11EdgeS004G008082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_414d92a497222498 : q11EdgeS004G008082P01AtanH2 = N3.frac (173777702653155748223290852659863009820344139193407615577179120268211361499) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G008082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P01AtanH2_exact : hsum (-q11EdgeS004G008082P01AtanDown ^ 2) 2 4 = q11EdgeS004G008082P01AtanH2 := by
  have hBridge1 : q11EdgeS004G008082P01AtanDown = N3.frac (105408374141) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105408374141 : Int) * (105408374141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11110925339049037487881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082P01AtanDown * q11EdgeS004G008082P01AtanDown) = N3.frac (11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P01AtanDown ^ 2) = (q11EdgeS004G008082P01AtanDown * q11EdgeS004G008082P01AtanDown) := pow_two q11EdgeS004G008082P01AtanDown
  have hBridge8 : (q11EdgeS004G008082P01AtanDown ^ 2) = N3.frac (11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P01AtanDown ^ 2)) = N3.frac (-11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P01AtanH2 = N3.frac (173777702653155748223290852659863009820344139193407615577179120268211361499) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_414d92a497222498
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P01AtanH3 = N3.frac (143662153705250069677977909020884682404153438889455) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ab1d22436c1b2bcc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11110925339049037487881 : Int) * (143662153705250069677977909020884682404153438889455 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-228031351980860081091119982737184649315353319455732255371978731951599265 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P01AtanDown ^ 2)) * q11EdgeS004G008082P01AtanH3) = N3.frac (-228031351980860081091119982737184649315353319455732255371978731951599265) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-228031351980860081091119982737184649315353319455732255371978731951599265 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173777702653155748223290852659863009820344139193407615577179120268211361499 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G008082P01AtanDown ^ 2)) * q11EdgeS004G008082P01AtanH3)) = N3.frac (173777702653155748223290852659863009820344139193407615577179120268211361499) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173777702653155748223290852659863009820344139193407615577179120268211361499 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173777702653155748223290852659863009820344139193407615577179120268211361499 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G008082P01AtanDown ^ 2)) * q11EdgeS004G008082P01AtanH3)) = q11EdgeS004G008082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P01AtanDown ^ 2) 2 3 q11EdgeS004G008082P01AtanH3 q11EdgeS004G008082P01AtanH2 q11EdgeS004G008082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_daa133e8d74f7ab9 : q11EdgeS004G008082P01AtanH1 = N3.frac (350507029847179486241943072806640806332895332466024346033876868590072497633188443974518690622041421) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G008082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P01AtanH1_exact : hsum (-q11EdgeS004G008082P01AtanDown ^ 2) 1 5 = q11EdgeS004G008082P01AtanH1 := by
  have hBridge1 : q11EdgeS004G008082P01AtanDown = N3.frac (105408374141) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105408374141 : Int) * (105408374141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11110925339049037487881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082P01AtanDown * q11EdgeS004G008082P01AtanDown) = N3.frac (11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P01AtanDown ^ 2) = (q11EdgeS004G008082P01AtanDown * q11EdgeS004G008082P01AtanDown) := pow_two q11EdgeS004G008082P01AtanDown
  have hBridge8 : (q11EdgeS004G008082P01AtanDown ^ 2) = N3.frac (11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P01AtanDown ^ 2)) = N3.frac (-11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P01AtanH1 = N3.frac (350507029847179486241943072806640806332895332466024346033876868590072497633188443974518690622041421) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_daa133e8d74f7ab9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P01AtanH2 = N3.frac (173777702653155748223290852659863009820344139193407615577179120268211361499) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_414d92a497222498
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-11110925339049037487881 : Int) * (173777702653155748223290852659863009820344139193407615577179120268211361499 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-1930831079770677353235508711335292576550913722823361007384996700593757120617246779270053722493619 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P01AtanDown ^ 2)) * q11EdgeS004G008082P01AtanH2) = N3.frac (-1930831079770677353235508711335292576550913722823361007384996700593757120617246779270053722493619) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-1930831079770677353235508711335292576550913722823361007384996700593757120617246779270053722493619 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (350507029847179486241943072806640806332895332466024346033876868590072497633188443974518690622041421 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G008082P01AtanDown ^ 2)) * q11EdgeS004G008082P01AtanH2)) = N3.frac (350507029847179486241943072806640806332895332466024346033876868590072497633188443974518690622041421) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (350507029847179486241943072806640806332895332466024346033876868590072497633188443974518690622041421 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (350507029847179486241943072806640806332895332466024346033876868590072497633188443974518690622041421 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G008082P01AtanDown ^ 2)) * q11EdgeS004G008082P01AtanH2)) = q11EdgeS004G008082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P01AtanDown ^ 2) 1 4 q11EdgeS004G008082P01AtanH2 q11EdgeS004G008082P01AtanH1 q11EdgeS004G008082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_23c717222410639c : q11EdgeS004G008082P01AtanH0 = N3.frac (1274319232213575908044085046599909429520982161482537190165320230701284275993177848422496389404201895156511417062976241702219) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G008082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P01AtanH0_exact : hsum (-q11EdgeS004G008082P01AtanDown ^ 2) 0 6 = q11EdgeS004G008082P01AtanH0 := by
  have hBridge1 : q11EdgeS004G008082P01AtanDown = N3.frac (105408374141) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105408374141 : Int) * (105408374141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11110925339049037487881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082P01AtanDown * q11EdgeS004G008082P01AtanDown) = N3.frac (11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P01AtanDown ^ 2) = (q11EdgeS004G008082P01AtanDown * q11EdgeS004G008082P01AtanDown) := pow_two q11EdgeS004G008082P01AtanDown
  have hBridge8 : (q11EdgeS004G008082P01AtanDown ^ 2) = N3.frac (11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P01AtanDown ^ 2)) = N3.frac (-11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P01AtanH0 = N3.frac (1274319232213575908044085046599909429520982161482537190165320230701284275993177848422496389404201895156511417062976241702219) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_23c717222410639c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P01AtanH1 = N3.frac (350507029847179486241943072806640806332895332466024346033876868590072497633188443974518690622041421) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_daa133e8d74f7ab9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-11110925339049037487881 : Int) * (350507029847179486241943072806640806332895332466024346033876868590072497633188443974518690622041421 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-3894457439443843835594943541581448272222205967928448685856150786336296905158542919178060469466331404260653063533767518901 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P01AtanDown ^ 2)) * q11EdgeS004G008082P01AtanH1) = N3.frac (-3894457439443843835594943541581448272222205967928448685856150786336296905158542919178060469466331404260653063533767518901) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-3894457439443843835594943541581448272222205967928448685856150786336296905158542919178060469466331404260653063533767518901 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1274319232213575908044085046599909429520982161482537190165320230701284275993177848422496389404201895156511417062976241702219 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G008082P01AtanDown ^ 2)) * q11EdgeS004G008082P01AtanH1)) = N3.frac (1274319232213575908044085046599909429520982161482537190165320230701284275993177848422496389404201895156511417062976241702219) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1274319232213575908044085046599909429520982161482537190165320230701284275993177848422496389404201895156511417062976241702219 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1274319232213575908044085046599909429520982161482537190165320230701284275993177848422496389404201895156511417062976241702219 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G008082P01AtanDown ^ 2)) * q11EdgeS004G008082P01AtanH1)) = q11EdgeS004G008082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P01AtanDown ^ 2) 0 5 q11EdgeS004G008082P01AtanH1 q11EdgeS004G008082P01AtanH0 q11EdgeS004G008082P01AtanH1_exact hBridge33
theorem q11EdgeS004G008082P01AtanP0_exact : (q11EdgeS004G008082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G008082P01AtanP0 := by
  have hBridge1 : q11EdgeS004G008082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G008082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b78758ee1d87a651 : q11EdgeS004G008082P01AtanP1 = N3.frac (11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G008082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P01AtanP1_exact : (q11EdgeS004G008082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G008082P01AtanP1 := by
  have hBridge1 : q11EdgeS004G008082P01AtanP1 = N3.frac (11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b78758ee1d87a651
  have hBridge2 : q11EdgeS004G008082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G008082P01AtanDown = N3.frac (105408374141) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105408374141 : Int) * (105408374141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11110925339049037487881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082P01AtanDown * q11EdgeS004G008082P01AtanDown) = N3.frac (11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P01AtanDown ^ 2) = (q11EdgeS004G008082P01AtanDown * q11EdgeS004G008082P01AtanDown) := pow_two q11EdgeS004G008082P01AtanDown
  have hBridge10 : (q11EdgeS004G008082P01AtanDown ^ 2) = N3.frac (11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11110925339049037487881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11110925339049037487881 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P01AtanP0 * (q11EdgeS004G008082P01AtanDown ^ 2)) = N3.frac (11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11110925339049037487881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11110925339049037487881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P01AtanP0 * (q11EdgeS004G008082P01AtanDown ^ 2)) = q11EdgeS004G008082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P01AtanDown ^ 2) 0 q11EdgeS004G008082P01AtanP0 q11EdgeS004G008082P01AtanP1 q11EdgeS004G008082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e15f99bbe8bbd111 : q11EdgeS004G008082P01AtanP2 = N3.frac (123452661889921968654318221308535679221870161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G008082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P01AtanP2_exact : (q11EdgeS004G008082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G008082P01AtanP2 := by
  have hBridge1 : q11EdgeS004G008082P01AtanP2 = N3.frac (123452661889921968654318221308535679221870161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e15f99bbe8bbd111
  have hBridge2 : q11EdgeS004G008082P01AtanP1 = N3.frac (11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b78758ee1d87a651
  have hBridge3 : q11EdgeS004G008082P01AtanDown = N3.frac (105408374141) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105408374141 : Int) * (105408374141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11110925339049037487881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082P01AtanDown * q11EdgeS004G008082P01AtanDown) = N3.frac (11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P01AtanDown ^ 2) = (q11EdgeS004G008082P01AtanDown * q11EdgeS004G008082P01AtanDown) := pow_two q11EdgeS004G008082P01AtanDown
  have hBridge10 : (q11EdgeS004G008082P01AtanDown ^ 2) = N3.frac (11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11110925339049037487881 : Int) * (11110925339049037487881 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (123452661889921968654318221308535679221870161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P01AtanP1 * (q11EdgeS004G008082P01AtanDown ^ 2)) = N3.frac (123452661889921968654318221308535679221870161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (123452661889921968654318221308535679221870161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (123452661889921968654318221308535679221870161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P01AtanP1 * (q11EdgeS004G008082P01AtanDown ^ 2)) = q11EdgeS004G008082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P01AtanDown ^ 2) 1 q11EdgeS004G008082P01AtanP1 q11EdgeS004G008082P01AtanP2 q11EdgeS004G008082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e29bc18cc5271016 : q11EdgeS004G008082P01AtanP3 = N3.frac (1371673309165787438665332296000340606907587769154608140530193018841) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G008082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P01AtanP3_exact : (q11EdgeS004G008082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G008082P01AtanP3 := by
  have hBridge1 : q11EdgeS004G008082P01AtanP3 = N3.frac (1371673309165787438665332296000340606907587769154608140530193018841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e29bc18cc5271016
  have hBridge2 : q11EdgeS004G008082P01AtanP2 = N3.frac (123452661889921968654318221308535679221870161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e15f99bbe8bbd111
  have hBridge3 : q11EdgeS004G008082P01AtanDown = N3.frac (105408374141) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105408374141 : Int) * (105408374141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11110925339049037487881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082P01AtanDown * q11EdgeS004G008082P01AtanDown) = N3.frac (11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P01AtanDown ^ 2) = (q11EdgeS004G008082P01AtanDown * q11EdgeS004G008082P01AtanDown) := pow_two q11EdgeS004G008082P01AtanDown
  have hBridge10 : (q11EdgeS004G008082P01AtanDown ^ 2) = N3.frac (11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (123452661889921968654318221308535679221870161 : Int) * (11110925339049037487881 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1371673309165787438665332296000340606907587769154608140530193018841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P01AtanP2 * (q11EdgeS004G008082P01AtanDown ^ 2)) = N3.frac (1371673309165787438665332296000340606907587769154608140530193018841) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1371673309165787438665332296000340606907587769154608140530193018841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1371673309165787438665332296000340606907587769154608140530193018841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P01AtanP2 * (q11EdgeS004G008082P01AtanDown ^ 2)) = q11EdgeS004G008082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P01AtanDown ^ 2) 2 q11EdgeS004G008082P01AtanP2 q11EdgeS004G008082P01AtanP3 q11EdgeS004G008082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_86be1c0e88c5790f : q11EdgeS004G008082P01AtanP4 = N3.frac (15240559727707392017429457416228606065200109982949521217349457429907924597175006342165921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G008082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P01AtanP4_exact : (q11EdgeS004G008082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G008082P01AtanP4 := by
  have hBridge1 : q11EdgeS004G008082P01AtanP4 = N3.frac (15240559727707392017429457416228606065200109982949521217349457429907924597175006342165921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_86be1c0e88c5790f
  have hBridge2 : q11EdgeS004G008082P01AtanP3 = N3.frac (1371673309165787438665332296000340606907587769154608140530193018841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e29bc18cc5271016
  have hBridge3 : q11EdgeS004G008082P01AtanDown = N3.frac (105408374141) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105408374141 : Int) * (105408374141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11110925339049037487881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082P01AtanDown * q11EdgeS004G008082P01AtanDown) = N3.frac (11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P01AtanDown ^ 2) = (q11EdgeS004G008082P01AtanDown * q11EdgeS004G008082P01AtanDown) := pow_two q11EdgeS004G008082P01AtanDown
  have hBridge10 : (q11EdgeS004G008082P01AtanDown ^ 2) = N3.frac (11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1371673309165787438665332296000340606907587769154608140530193018841 : Int) * (11110925339049037487881 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (15240559727707392017429457416228606065200109982949521217349457429907924597175006342165921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P01AtanP3 * (q11EdgeS004G008082P01AtanDown ^ 2)) = N3.frac (15240559727707392017429457416228606065200109982949521217349457429907924597175006342165921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15240559727707392017429457416228606065200109982949521217349457429907924597175006342165921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (15240559727707392017429457416228606065200109982949521217349457429907924597175006342165921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P01AtanP3 * (q11EdgeS004G008082P01AtanDown ^ 2)) = q11EdgeS004G008082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P01AtanDown ^ 2) 3 q11EdgeS004G008082P01AtanP3 q11EdgeS004G008082P01AtanP4 q11EdgeS004G008082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_08e8c95b61c1caa8 : q11EdgeS004G008082P01AtanP5 = N3.frac (169336721259874361107010395946964702105301703957788466740894967239196302229314181044036866961512278490328703401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G008082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P01AtanP5_exact : (q11EdgeS004G008082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G008082P01AtanP5 := by
  have hBridge1 : q11EdgeS004G008082P01AtanP5 = N3.frac (169336721259874361107010395946964702105301703957788466740894967239196302229314181044036866961512278490328703401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_08e8c95b61c1caa8
  have hBridge2 : q11EdgeS004G008082P01AtanP4 = N3.frac (15240559727707392017429457416228606065200109982949521217349457429907924597175006342165921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_86be1c0e88c5790f
  have hBridge3 : q11EdgeS004G008082P01AtanDown = N3.frac (105408374141) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105408374141 : Int) * (105408374141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11110925339049037487881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082P01AtanDown * q11EdgeS004G008082P01AtanDown) = N3.frac (11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P01AtanDown ^ 2) = (q11EdgeS004G008082P01AtanDown * q11EdgeS004G008082P01AtanDown) := pow_two q11EdgeS004G008082P01AtanDown
  have hBridge10 : (q11EdgeS004G008082P01AtanDown ^ 2) = N3.frac (11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15240559727707392017429457416228606065200109982949521217349457429907924597175006342165921 : Int) * (11110925339049037487881 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (169336721259874361107010395946964702105301703957788466740894967239196302229314181044036866961512278490328703401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P01AtanP4 * (q11EdgeS004G008082P01AtanDown ^ 2)) = N3.frac (169336721259874361107010395946964702105301703957788466740894967239196302229314181044036866961512278490328703401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (169336721259874361107010395946964702105301703957788466740894967239196302229314181044036866961512278490328703401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (169336721259874361107010395946964702105301703957788466740894967239196302229314181044036866961512278490328703401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P01AtanP4 * (q11EdgeS004G008082P01AtanDown ^ 2)) = q11EdgeS004G008082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P01AtanDown ^ 2) 4 q11EdgeS004G008082P01AtanP4 q11EdgeS004G008082P01AtanP5 q11EdgeS004G008082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4e30380c992c3b23 : q11EdgeS004G008082P01AtanP6 = N3.frac (1881487667077821890196907262897920648795773641842691969007047340708929276957875103452972707408727110628760224707088568707732980983281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G008082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P01AtanP6_exact : (q11EdgeS004G008082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G008082P01AtanP6 := by
  have hBridge1 : q11EdgeS004G008082P01AtanP6 = N3.frac (1881487667077821890196907262897920648795773641842691969007047340708929276957875103452972707408727110628760224707088568707732980983281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4e30380c992c3b23
  have hBridge2 : q11EdgeS004G008082P01AtanP5 = N3.frac (169336721259874361107010395946964702105301703957788466740894967239196302229314181044036866961512278490328703401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_08e8c95b61c1caa8
  have hBridge3 : q11EdgeS004G008082P01AtanDown = N3.frac (105408374141) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105408374141 : Int) * (105408374141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11110925339049037487881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082P01AtanDown * q11EdgeS004G008082P01AtanDown) = N3.frac (11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P01AtanDown ^ 2) = (q11EdgeS004G008082P01AtanDown * q11EdgeS004G008082P01AtanDown) := pow_two q11EdgeS004G008082P01AtanDown
  have hBridge10 : (q11EdgeS004G008082P01AtanDown ^ 2) = N3.frac (11110925339049037487881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (169336721259874361107010395946964702105301703957788466740894967239196302229314181044036866961512278490328703401 : Int) * (11110925339049037487881 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1881487667077821890196907262897920648795773641842691969007047340708929276957875103452972707408727110628760224707088568707732980983281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P01AtanP5 * (q11EdgeS004G008082P01AtanDown ^ 2)) = N3.frac (1881487667077821890196907262897920648795773641842691969007047340708929276957875103452972707408727110628760224707088568707732980983281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1881487667077821890196907262897920648795773641842691969007047340708929276957875103452972707408727110628760224707088568707732980983281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1881487667077821890196907262897920648795773641842691969007047340708929276957875103452972707408727110628760224707088568707732980983281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P01AtanP5 * (q11EdgeS004G008082P01AtanDown ^ 2)) = q11EdgeS004G008082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P01AtanDown ^ 2) 5 q11EdgeS004G008082P01AtanP5 q11EdgeS004G008082P01AtanP6 q11EdgeS004G008082P01AtanP5_exact hBridge19
def q11EdgeS004G008082P01AtanSeries : QI := ⟨((2111039490958936583538479020165705243969561458888074121975244020442276900351811728470241060724477968887024608057764380915471910847195751885342133899808140229757 : Rat) / (6435 * 2 ^ 520)), ((2111039490979221376770155916309631405209999822090529153448740621399713929101132590067777285956061247488097967713764736210203857449273276822748370828250716767107 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS004G008082P01AtanShifted : QI := ⟨((717354049546471893099225432560177498071738844796071841495650202965798035350997290036472988187943189891909196381877210935150784162969646665539417680933202594593303431158616557 : Rat) / (613689422607421875 * 2 ^ 520)), ((717354049548406401735304445343882888501840896993007857275777291237307129499516256135009975074611127675768642997445068234575036517198782585003063322376526983124407888255987219 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS004G008082P01AtanPositive : QI := ⟨((2591413518803093159689405358636888319630935219282981650993905898287352463955441122809076588882515636822328046430819659538314851405620088187440332674568465037373437787764871661 : Rat) / (613689422607421875 * 2 ^ 520)), ((2591413518805027668336016505701499546527804709329460467046290032342005119064122578884462886259115614986524414568446113463372081666029648635376134838948175678053626782381059603 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS004G008082P01AtanValue : QI := ⟨((1352664721273 : Rat) / 1099511627776), ((1352664721275 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b44082094e878b8c : q11EdgeS004G008082P01AtanSeries.lo = N3.frac (2111039490958936583538479020165705243969561458888074121975244020442276900351811728470241060724477968887024608057764380915471910847195751885342133899808140229757) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_47618a21aa553f41 : q11EdgeS004G008082P01AtanSeries.hi = N3.frac (2111039490979221376770155916309631405209999822090529153448740621399713929101132590067777285956061247488097967713764736210203857449273276822748370828250716767107) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P01AtanSeries_exact : atser q11EdgeS004G008082P01AtanRatio = q11EdgeS004G008082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G008082P01AtanRatio q11EdgeS004G008082P01AtanDown q11EdgeS004G008082P01AtanUp q11EdgeS004G008082P01AtanH0 q11EdgeS004G008082P01AtanP6 q11EdgeS004G008082P01AtanSeries
    q11EdgeS004G008082P01AtanDown_exact q11EdgeS004G008082P01AtanUp_exact q11EdgeS004G008082P01AtanH0_exact q11EdgeS004G008082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P01AtanDown = N3.frac (105408374141) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G008082P01AtanUp = N3.frac (52704187071) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G008082P01AtanH0 = N3.frac (1274319232213575908044085046599909429520982161482537190165320230701284275993177848422496389404201895156511417062976241702219) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_23c717222410639c
  have hBridge7 : q11EdgeS004G008082P01AtanP6 = N3.frac (1881487667077821890196907262897920648795773641842691969007047340708929276957875103452972707408727110628760224707088568707732980983281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4e30380c992c3b23
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (105408374141 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105408374141 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G008082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (105408374141 : Int) * (1274319232213575908044085046599909429520982161482537190165320230701284275993177848422496389404201895156511417062976241702219 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (134323918404240468934614728114026673083661558087338159378892940520837407773089195010071886055539741442158811202112291044341547061918879 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G008082P01AtanDown * q11EdgeS004G008082P01AtanH0) = N3.frac (134323918404240468934614728114026673083661558087338159378892940520837407773089195010071886055539741442158811202112291044341547061918879) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (105408374141 : Int) * (1881487667077821890196907262897920648795773641842691969007047340708929276957875103452972707408727110628760224707088568707732980983281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (198324555953016297965235420928624267639194369138900607735710822355145917405084309201120028141200829885726255520904023985168902939410921713736621 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G008082P01AtanDown * q11EdgeS004G008082P01AtanP6) = N3.frac (198324555953016297965235420928624267639194369138900607735710822355145917405084309201120028141200829885726255520904023985168902939410921713736621) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (198324555953016297965235420928624267639194369138900607735710822355145917405084309201120028141200829885726255520904023985168902939410921713736621 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (198324555953016297965235420928624267639194369138900607735710822355145917405084309201120028141200829885726255520904023985168902939410921713736621 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G008082P01AtanDown * q11EdgeS004G008082P01AtanP6) / (13 : Rat)) = N3.frac (198324555953016297965235420928624267639194369138900607735710822355145917405084309201120028141200829885726255520904023985168902939410921713736621) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((134323918404240468934614728114026673083661558087338159378892940520837407773089195010071886055539741442158811202112291044341547061918879 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (198324555953016297965235420928624267639194369138900607735710822355145917405084309201120028141200829885726255520904023985168902939410921713736621 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2111039490958936583538479020165705243969561458888074121975244020442276900351811728470241060724477968887024608057764380915471910847195751885342133899808140229757 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G008082P01AtanDown * q11EdgeS004G008082P01AtanH0) - ((q11EdgeS004G008082P01AtanDown * q11EdgeS004G008082P01AtanP6) / (13 : Rat))) = N3.frac (2111039490958936583538479020165705243969561458888074121975244020442276900351811728470241060724477968887024608057764380915471910847195751885342133899808140229757) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((134323918404240468934614728114026673083661558087338159378892940520837407773089195010071886055539741442158811202112291044341547061918879 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (198324555953016297965235420928624267639194369138900607735710822355145917405084309201120028141200829885726255520904023985168902939410921713736621 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2111039490959132924848872506300690827036280796913036924400691532043935254065943322928472094190587077714884396879351249908437605830941069099252150712304739484547 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G008082P01AtanDown * q11EdgeS004G008082P01AtanH0) + ((q11EdgeS004G008082P01AtanDown * q11EdgeS004G008082P01AtanP6) / (13 : Rat))) = N3.frac (2111039490959132924848872506300690827036280796913036924400691532043935254065943322928472094190587077714884396879351249908437605830941069099252150712304739484547) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((52704187071 : Int) * 1099511627776 - (105408374141 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G008082P01AtanUp - q11EdgeS004G008082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((2111039490959132924848872506300690827036280796913036924400691532043935254065943322928472094190587077714884396879351249908437605830941069099252150712304739484547 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2111039490979221376770155916309631405209999822090529153448740621399713929101132590067777285956061247488097967713764736210203857449273276822748370828250716767107 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G008082P01AtanDown * q11EdgeS004G008082P01AtanH0) + ((q11EdgeS004G008082P01AtanDown * q11EdgeS004G008082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G008082P01AtanUp - q11EdgeS004G008082P01AtanDown)) = N3.frac (2111039490979221376770155916309631405209999822090529153448740621399713929101132590067777285956061247488097967713764736210203857449273276822748370828250716767107) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G008082P01AtanSeries.lo = N3.frac (2111039490958936583538479020165705243969561458888074121975244020442276900351811728470241060724477968887024608057764380915471910847195751885342133899808140229757) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b44082094e878b8c
  have hBridge52 : q11EdgeS004G008082P01AtanSeries.hi = N3.frac (2111039490979221376770155916309631405209999822090529153448740621399713929101132590067777285956061247488097967713764736210203857449273276822748370828250716767107) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47618a21aa553f41
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (2111039490958936583538479020165705243969561458888074121975244020442276900351811728470241060724477968887024608057764380915471910847195751885342133899808140229757 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2111039490958936583538479020165705243969561458888074121975244020442276900351811728470241060724477968887024608057764380915471910847195751885342133899808140229757 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G008082P01AtanDown * q11EdgeS004G008082P01AtanH0) - ((q11EdgeS004G008082P01AtanDown * q11EdgeS004G008082P01AtanP6) / (13 : Rat))) = q11EdgeS004G008082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (2111039490979221376770155916309631405209999822090529153448740621399713929101132590067777285956061247488097967713764736210203857449273276822748370828250716767107 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2111039490979221376770155916309631405209999822090529153448740621399713929101132590067777285956061247488097967713764736210203857449273276822748370828250716767107 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G008082P01AtanDown * q11EdgeS004G008082P01AtanH0) + ((q11EdgeS004G008082P01AtanDown * q11EdgeS004G008082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G008082P01AtanUp - q11EdgeS004G008082P01AtanDown)) = q11EdgeS004G008082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_942c4ef70f1b9385 : q11EdgeS004G008082P01AtanShifted.lo = N3.frac (717354049546471893099225432560177498071738844796071841495650202965798035350997290036472988187943189891909196381877210935150784162969646665539417680933202594593303431158616557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e4220364c255cae2 : q11EdgeS004G008082P01AtanShifted.hi = N3.frac (717354049548406401735304445343882888501840896993007857275777291237307129499516256135009975074611127675768642997445068234575036517198782585003063322376526983124407888255987219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P01AtanShifted_exact : atanS q11EdgeS004G008082P01AtanReduced = q11EdgeS004G008082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G008082P01AtanReduced q11EdgeS004G008082P01AtanRatio q11EdgeS004G008082P01AtanIndex q11EdgeS004G008082P01AtanSeries q11EdgeS004G008082P01AtanShifted
    q11EdgeS004G008082P01AtanIndex_exact q11EdgeS004G008082P01AtanRatio_exact q11EdgeS004G008082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G008082P01AtanSeries.lo = N3.frac (2111039490958936583538479020165705243969561458888074121975244020442276900351811728470241060724477968887024608057764380915471910847195751885342133899808140229757) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b44082094e878b8c
  have hBridge9 : q11EdgeS004G008082P01AtanSeries.hi = N3.frac (2111039490979221376770155916309631405209999822090529153448740621399713929101132590067777285956061247488097967713764736210203857449273276822748370828250716767107) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47618a21aa553f41
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2111039490958936583538479020165705243969561458888074121975244020442276900351811728470241060724477968887024608057764380915471910847195751885342133899808140229757 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (717354049546471893099225432560177498071738844796071841495650202965798035350997290036472988187943189891909196381877210935150784162969646665539417680933202594593303431158616557 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G008082P01AtanSeries.lo) = N3.frac (717354049546471893099225432560177498071738844796071841495650202965798035350997290036472988187943189891909196381877210935150784162969646665539417680933202594593303431158616557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2111039490979221376770155916309631405209999822090529153448740621399713929101132590067777285956061247488097967713764736210203857449273276822748370828250716767107 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (717354049548406401735304445343882888501840896993007857275777291237307129499516256135009975074611127675768642997445068234575036517198782585003063322376526983124407888255987219 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G008082P01AtanSeries.hi) = N3.frac (717354049548406401735304445343882888501840896993007857275777291237307129499516256135009975074611127675768642997445068234575036517198782585003063322376526983124407888255987219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G008082P01AtanShifted.lo = N3.frac (717354049546471893099225432560177498071738844796071841495650202965798035350997290036472988187943189891909196381877210935150784162969646665539417680933202594593303431158616557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_942c4ef70f1b9385
  have hBridge21 : q11EdgeS004G008082P01AtanShifted.hi = N3.frac (717354049548406401735304445343882888501840896993007857275777291237307129499516256135009975074611127675768642997445068234575036517198782585003063322376526983124407888255987219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4220364c255cae2
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (717354049546471893099225432560177498071738844796071841495650202965798035350997290036472988187943189891909196381877210935150784162969646665539417680933202594593303431158616557 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (717354049546471893099225432560177498071738844796071841495650202965798035350997290036472988187943189891909196381877210935150784162969646665539417680933202594593303431158616557 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G008082P01AtanSeries.lo) = q11EdgeS004G008082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (717354049548406401735304445343882888501840896993007857275777291237307129499516256135009975074611127675768642997445068234575036517198782585003063322376526983124407888255987219 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (717354049548406401735304445343882888501840896993007857275777291237307129499516256135009975074611127675768642997445068234575036517198782585003063322376526983124407888255987219 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G008082P01AtanSeries.hi) = q11EdgeS004G008082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G008082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_bedeade4c2cb6441 : q11EdgeS004G008082P01AtanPositive.lo = N3.frac (2591413518803093159689405358636888319630935219282981650993905898287352463955441122809076588882515636822328046430819659538314851405620088187440332674568465037373437787764871661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f89988a8e7e9b715 : q11EdgeS004G008082P01AtanPositive.hi = N3.frac (2591413518805027668336016505701499546527804709329460467046290032342005119064122578884462886259115614986524414568446113463372081666029648635376134838948175678053626782381059603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P01AtanPositive_exact : atanP q11EdgeS004G008082P01AtanMagnitude = q11EdgeS004G008082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G008082P01AtanMagnitude q11EdgeS004G008082P01AtanReduced q11EdgeS004G008082P01AtanShifted q11EdgeS004G008082P01AtanPositive
    q11EdgeS004G008082P01AtanReduced_exact q11EdgeS004G008082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P01AtanMagnitude = N3.frac (77421761383676566127) (27435281309375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27435281309375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27435281309374999999 rfl
  have hInt7 : (1 : Int) * 27435281309375000000 < (77421761383676566127 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49986480074301566126 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G008082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G008082P01AtanShifted.lo = N3.frac (717354049546471893099225432560177498071738844796071841495650202965798035350997290036472988187943189891909196381877210935150784162969646665539417680933202594593303431158616557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_942c4ef70f1b9385
  have hBridge24 : q11EdgeS004G008082P01AtanShifted.hi = N3.frac (717354049548406401735304445343882888501840896993007857275777291237307129499516256135009975074611127675768642997445068234575036517198782585003063322376526983124407888255987219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4220364c255cae2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (717354049548406401735304445343882888501840896993007857275777291237307129499516256135009975074611127675768642997445068234575036517198782585003063322376526983124407888255987219 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2591413518803093159689405358636888319630935219282981650993905898287352463955441122809076588882515636822328046430819659538314851405620088187440332674568465037373437787764871661 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G008082P01AtanShifted.hi) = N3.frac (2591413518803093159689405358636888319630935219282981650993905898287352463955441122809076588882515636822328046430819659538314851405620088187440332674568465037373437787764871661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (717354049546471893099225432560177498071738844796071841495650202965798035350997290036472988187943189891909196381877210935150784162969646665539417680933202594593303431158616557 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2591413518805027668336016505701499546527804709329460467046290032342005119064122578884462886259115614986524414568446113463372081666029648635376134838948175678053626782381059603 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G008082P01AtanShifted.lo) = N3.frac (2591413518805027668336016505701499546527804709329460467046290032342005119064122578884462886259115614986524414568446113463372081666029648635376134838948175678053626782381059603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G008082P01AtanPositive.lo = N3.frac (2591413518803093159689405358636888319630935219282981650993905898287352463955441122809076588882515636822328046430819659538314851405620088187440332674568465037373437787764871661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bedeade4c2cb6441
  have hBridge46 : q11EdgeS004G008082P01AtanPositive.hi = N3.frac (2591413518805027668336016505701499546527804709329460467046290032342005119064122578884462886259115614986524414568446113463372081666029648635376134838948175678053626782381059603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f89988a8e7e9b715
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (2591413518803093159689405358636888319630935219282981650993905898287352463955441122809076588882515636822328046430819659538314851405620088187440332674568465037373437787764871661 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2591413518803093159689405358636888319630935219282981650993905898287352463955441122809076588882515636822328046430819659538314851405620088187440332674568465037373437787764871661 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G008082P01AtanShifted.hi) = q11EdgeS004G008082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2591413518805027668336016505701499546527804709329460467046290032342005119064122578884462886259115614986524414568446113463372081666029648635376134838948175678053626782381059603 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2591413518805027668336016505701499546527804709329460467046290032342005119064122578884462886259115614986524414568446113463372081666029648635376134838948175678053626782381059603 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G008082P01AtanShifted.lo) = q11EdgeS004G008082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G008082P01AtanValue_exact : atanI q11EdgeS004G008082P01AtanArgument = q11EdgeS004G008082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G008082P01AtanArgument q11EdgeS004G008082P01AtanMagnitude q11EdgeS004G008082P01AtanPositive q11EdgeS004G008082P01AtanValue
    q11EdgeS004G008082P01AtanMagnitude_exact q11EdgeS004G008082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P01AtanArgument = N3.frac (77421761383676566127) (27435281309375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27435281309375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27435281309374999999 rfl
  have hInt7 : (0 : Int) * 27435281309375000000 ≤ (77421761383676566127 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77421761383676566127 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G008082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G008082P01AtanPositive.lo = N3.frac (2591413518803093159689405358636888319630935219282981650993905898287352463955441122809076588882515636822328046430819659538314851405620088187440332674568465037373437787764871661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bedeade4c2cb6441
  have hBridge10 : q11EdgeS004G008082P01AtanPositive.hi = N3.frac (2591413518805027668336016505701499546527804709329460467046290032342005119064122578884462886259115614986524414568446113463372081666029648635376134838948175678053626782381059603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f89988a8e7e9b715
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1352664721273 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (2591413518803093159689405358636888319630935219282981650993905898287352463955441122809076588882515636822328046430819659538314851405620088187440332674568465037373437787764871661 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1660629178090103243509648685633888745781681074473650217188638919859741715812349816415007511217077100906413061954275781193756542995082940888715262837013769610422456737842855936 rfl
  have hInt13 : (2591413518803093159689405358636888319630935219282981650993905898287352463955441122809076588882515636822328046430819659538314851405620088187440332674568465037373437787764871661 : Int) * 1099511627776 < ((1352664721273 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 445797678091064049843838884274671308669728082155061974843859075510120382174058259652376793194642224220182519281809124500674761592194309541101644666749686389577543262157144063 rfl
  have hBridge14 : (rdn q11EdgeS004G008082P01AtanPositive.lo) = N3.frac (1352664721273) 1099511627776 := root129_rdn_cert (1352664721273 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1352664721275 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2591413518805027668336016505701499546527804709329460467046290032342005119064122578884462886259115614986524414568446113463372081666029648635376134838948175678053626782381059603 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1681217072891105005273375445706774970965224852703095745223476689316549576339774136898663690526962709688821428896530433080285414950367227364337927215392758916188161206206332927 rfl
  have hInt17 : (2591413518805027668336016505701499546527804709329460467046290032342005119064122578884462886259115614986524414568446113463372081666029648635376134838948175678053626782381059603 : Int) * 1099511627776 ≤ (1352664721275 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 425209783290062288080112124201785083486184303925616446809021306053312521646633939168720613884756615437774152339554472614145889636910023065478980288370697083811838793793667072 rfl
  have hBridge18 : (rup q11EdgeS004G008082P01AtanPositive.hi) = N3.frac (1352664721275) 1099511627776 := root129_rup_cert (1352664721275 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G008082P01AtanValue.lo = N3.frac (1352664721273) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G008082P01AtanValue.hi = N3.frac (1352664721275) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1352664721273 : Int) * 1099511627776 = (1352664721273 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G008082P01AtanPositive.lo) = q11EdgeS004G008082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1352664721275 : Int) * 1099511627776 = (1352664721275 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G008082P01AtanPositive.hi) = q11EdgeS004G008082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G008082P01 : EV := ⟨⟨((44468665015 : Rat) / 274877906944), ((177874660065 : Rat) / 1099511627776)⟩, ⟨((718366547293 : Rat) / 1099511627776), ((359183273647 : Rat) / 549755813888)⟩, ⟨((1352664721273 : Rat) / 1099511627776), ((1352664721275 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G008082P01AtU_exact : edge q11EdgeS004G008082P01U q11EdgeS004G008082Y = q11EdgeS004G008082P01 := by
  refine q11Edge082_exact q11EdgeS004G008082P01U q11EdgeS004G008082Y q11EdgeS004G008082P01LogArgument q11EdgeS004G008082P01AtanArgument q11EdgeS004G008082P01LogValue q11EdgeS004G008082P01AtanValue q11EdgeS004G008082P01
    q11EdgeS004G008082P01LogArgument_exact q11EdgeS004G008082P01AtanArgument_exact q11EdgeS004G008082P01LogValue_exact q11EdgeS004G008082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P01U = N3.frac (77421761383676566127) (42736911874187802500) := rfl
  have hBridge5 : q11EdgeS004G008082Y = N3.frac (10974112523750000) (17094764749675121) := rfl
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
  have hInt17 : 0 < (42736911874187802500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42736911874187802499 rfl
  have hInt18 : (0 : Int) * 42736911874187802500 ≤ (77421761383676566127 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77421761383676566127 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G008082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17094764749675121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17094764749675120 rfl
  have hInt22 : (0 : Int) * 17094764749675121 ≤ (10974112523750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10974112523750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G008082P01LogValue.lo = N3.frac (718366547293) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G008082P01LogValue.hi = N3.frac (359183273647) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (718366547293 : Int) * (1099511627776 : Int) = (718366547293 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P01LogValue.lo) = N3.frac (718366547293) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (359183273647 : Int) * (549755813888 : Int) = (359183273647 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P01LogValue.hi) = N3.frac (359183273647) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G008082P01AtanValue.lo = N3.frac (1352664721273) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G008082P01AtanValue.hi = N3.frac (1352664721275) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((718366547293 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-381145080483 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P01LogValue.lo) - (1 : Rat)) = N3.frac (-381145080483) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (42736911874187802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (46989731540907693644699402240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (77421761383676566127 : Int) * (-381145080483 : Int) * (46989731540907693644699402240000 : Int) = (-29508923473717026238916486599341 : Int) * 42736911874187802500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P01LogValue.lo) - (1 : Rat))) = N3.frac (-29508923473717026238916486599341) (46989731540907693644699402240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1174743288522692341117485056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10974112523750000 : Int) * (1352664721273 : Int) * (1174743288522692341117485056 : Int) = (927768428634802021420859375 : Int) * 17094764749675121 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G008082Y * q11EdgeS004G008082P01AtanValue.lo) = N3.frac (927768428634802021420859375) (1174743288522692341117485056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (46989731540907693644699402240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1174743288522692341117485056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (46989731540907693644699402240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-29508923473717026238916486599341 : Int) * 1174743288522692341117485056 + (927768428634802021420859375 : Int) * 46989731540907693644699402240000) * (46989731540907693644699402240000 : Int) = (7601813671675054617917888400659 : Int) * 46989731540907693644699402240000 * 1174743288522692341117485056 := rfl
  have hBridge57 : ((q11EdgeS004G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P01AtanValue.lo)) = N3.frac (7601813671675054617917888400659) (46989731540907693644699402240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((359183273647 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-190572540241 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P01LogValue.hi) - (1 : Rat)) = N3.frac (-190572540241) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (42736911874187802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (23494865770453846822349701120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (77421761383676566127 : Int) * (-190572540241 : Int) * (23494865770453846822349701120000 : Int) = (-14754461736819802238766405016607 : Int) * 42736911874187802500 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P01LogValue.hi) - (1 : Rat))) = N3.frac (-14754461736819802238766405016607) (23494865770453846822349701120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1174743288522692341117485056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10974112523750000 : Int) * (1352664721275 : Int) * (1174743288522692341117485056 : Int) = (927768428636173785486328125 : Int) * 17094764749675121 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G008082Y * q11EdgeS004G008082P01AtanValue.hi) = N3.frac (927768428636173785486328125) (1174743288522692341117485056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (23494865770453846822349701120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1174743288522692341117485056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (23494865770453846822349701120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-14754461736819802238766405016607 : Int) * 1174743288522692341117485056 + (927768428636173785486328125 : Int) * 23494865770453846822349701120000) * (23494865770453846822349701120000 : Int) = (3800906835903673470960157483393 : Int) * 23494865770453846822349701120000 * 1174743288522692341117485056 := rfl
  have hBridge77 : ((q11EdgeS004G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P01AtanValue.hi)) = N3.frac (3800906835903673470960157483393) (23494865770453846822349701120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (46989731540907693644699402240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (177874660060 : Int) * 46989731540907693644699402240000 ≤ (7601813671675054617917888400659 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43674536591074616992083826704384 rfl
  have hInt80 : (7601813671675054617917888400659 : Int) * 1099511627776 < ((177874660060 : Int)+1) * 46989731540907693644699402240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3315194949833076652615575535615 rfl
  have hBridge81 : (rdn ((q11EdgeS004G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P01AtanValue.lo))) = N3.frac (177874660060) 1099511627776 := root129_rdn_cert (177874660060 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (23494865770453846822349701120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((177874660065 : Int)-1) * 23494865770453846822349701120000 < (3800906835903673470960157483393 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 586279466810935754745045843967 rfl
  have hInt84 : (3800906835903673470960157483393 : Int) * 1099511627776 ≤ (177874660065 : Int) * 23494865770453846822349701120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22908586303642911067604655276032 rfl
  have hBridge85 : (rup ((q11EdgeS004G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P01AtanValue.hi))) = N3.frac (177874660065) 1099511627776 := root129_rup_cert (177874660065 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G008082P01.g.lo = N3.frac (44468665015) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (177874660060 : Int) * 274877906944 = (44468665015 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P01AtanValue.lo))) = q11EdgeS004G008082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G008082P01.g.hi = N3.frac (177874660065) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (177874660065 : Int) * 1099511627776 = (177874660065 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P01AtanValue.hi))) = q11EdgeS004G008082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G008082P01.l.lo = N3.frac (718366547293) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (718366547293 : Int) * 1099511627776 = (718366547293 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P01LogValue.lo) = q11EdgeS004G008082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G008082P01.l.hi = N3.frac (359183273647) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (359183273647 : Int) * 549755813888 = (359183273647 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P01LogValue.hi) = q11EdgeS004G008082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G008082P01.a.lo = N3.frac (1352664721273) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1352664721273 : Int) * 1099511627776 = (1352664721273 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G008082P01AtanValue.lo = q11EdgeS004G008082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G008082P01.a.hi = N3.frac (1352664721275) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1352664721275 : Int) * 1099511627776 = (1352664721275 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G008082P01AtanValue.hi = q11EdgeS004G008082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G008082P01_exact : edge (q11EdgeS004G008082X - pinnedEdge 1) q11EdgeS004G008082Y = q11EdgeS004G008082P01 := by
  rw [q11EdgeS004G008082P01U_exact]
  exact q11EdgeS004G008082P01AtU_exact

end Li2Lean.P0.Q11Data
end
