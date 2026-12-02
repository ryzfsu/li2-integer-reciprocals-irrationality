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
def q11EdgeS002G036082P02U : Rat := ((9505904558279243808349 : Rat) / 5040134484344442005000)
def q11EdgeS002G036082P02LogArgument : Rat := ((91414567717867546937336552213985253042105801 : Rat) / 25402955620278014310395841134808420025000000)
def q11EdgeS002G036082P02AtanArgument : Rat := ((9505904558279243808349 : Rat) / 1025839288950000000000)
theorem q11EdgeS002G036082P02U_exact : q11EdgeS002G036082X - pinnedEdge 2 = q11EdgeS002G036082P02U := by
  have hBridge1 : q11EdgeS002G036082X = N3.frac (12025971800451464810849) (5040134484344442005000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025971800451464810849 : Int) * 32 - (16 : Int) * 5040134484344442005000) * (5040134484344442005000 : Int) = (9505904558279243808349 : Int) * 5040134484344442005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G036082X - pinnedEdge 2) = N3.frac (9505904558279243808349) (5040134484344442005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G036082P02U = N3.frac (9505904558279243808349) (5040134484344442005000) := rfl
  have hInt9 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9505904558279243808349 : Int) * 5040134484344442005000 = (9505904558279243808349 : Int) * 5040134484344442005000 := rfl
  have hBridge12 : (q11EdgeS002G036082X - pinnedEdge 2) = q11EdgeS002G036082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G036082P02LogArgument_exact : q11EdgeS002G036082P02U ^ 2 + q11EdgeS002G036082Y ^ 2 = q11EdgeS002G036082P02LogArgument := by
  have hBridge1 : q11EdgeS002G036082P02U = N3.frac (9505904558279243808349) (5040134484344442005000) := rfl
  have hInt2 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9505904558279243808349 : Int) * (9505904558279243808349 : Int) * (25402955620278014310395841134808420025000000 : Int) = (90362221471114105345234052213985253042105801 : Int) * 5040134484344442005000 * 5040134484344442005000 := rfl
  have hBridge6 : (q11EdgeS002G036082P02U * q11EdgeS002G036082P02U) = N3.frac (90362221471114105345234052213985253042105801) (25402955620278014310395841134808420025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P02U ^ 2) = (q11EdgeS002G036082P02U * q11EdgeS002G036082P02U) := pow_two q11EdgeS002G036082P02U
  have hBridge8 : (q11EdgeS002G036082P02U ^ 2) = N3.frac (90362221471114105345234052213985253042105801) (25402955620278014310395841134808420025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082Y = N3.frac (205167857790000000) (1008026896868888401) := rfl
  have hInt10 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1016118224811120572415833645392336801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (205167857790000000 : Int) * (205167857790000000 : Int) * (1016118224811120572415833645392336801 : Int) = (42093849870137663684100000000000000 : Int) * 1008026896868888401 * 1008026896868888401 := rfl
  have hBridge14 : (q11EdgeS002G036082Y * q11EdgeS002G036082Y) = N3.frac (42093849870137663684100000000000000) (1016118224811120572415833645392336801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G036082Y ^ 2) = (q11EdgeS002G036082Y * q11EdgeS002G036082Y) := pow_two q11EdgeS002G036082Y
  have hBridge16 : (q11EdgeS002G036082Y ^ 2) = N3.frac (42093849870137663684100000000000000) (1016118224811120572415833645392336801) := hBridge15.trans hBridge14
  have hInt17 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1016118224811120572415833645392336801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((90362221471114105345234052213985253042105801 : Int) * 1016118224811120572415833645392336801 + (42093849870137663684100000000000000 : Int) * 25402955620278014310395841134808420025000000) * (25402955620278014310395841134808420025000000 : Int) = (91414567717867546937336552213985253042105801 : Int) * 25402955620278014310395841134808420025000000 * 1016118224811120572415833645392336801 := rfl
  have hBridge21 : ((q11EdgeS002G036082P02U ^ 2) + (q11EdgeS002G036082Y ^ 2)) = N3.frac (91414567717867546937336552213985253042105801) (25402955620278014310395841134808420025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G036082P02LogArgument = N3.frac (91414567717867546937336552213985253042105801) (25402955620278014310395841134808420025000000) := rfl
  have hInt23 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91414567717867546937336552213985253042105801 : Int) * 25402955620278014310395841134808420025000000 = (91414567717867546937336552213985253042105801 : Int) * 25402955620278014310395841134808420025000000 := rfl
  have hBridge26 : ((q11EdgeS002G036082P02U ^ 2) + (q11EdgeS002G036082Y ^ 2)) = q11EdgeS002G036082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G036082P02AtanArgument_exact : q11EdgeS002G036082P02U / q11EdgeS002G036082Y = q11EdgeS002G036082P02AtanArgument := by
  have hBridge1 : q11EdgeS002G036082P02U = N3.frac (9505904558279243808349) (5040134484344442005000) := rfl
  have hBridge2 : q11EdgeS002G036082Y = N3.frac (205167857790000000) (1008026896868888401) := rfl
  have hInt3 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1025839288950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (205167857790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9505904558279243808349 : Int) * 1008026896868888401 * (1025839288950000000000 : Int) = (9505904558279243808349 : Int) * 5040134484344442005000 * (205167857790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G036082P02U / q11EdgeS002G036082Y) = N3.frac (9505904558279243808349) (1025839288950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G036082P02AtanArgument = N3.frac (9505904558279243808349) (1025839288950000000000) := rfl
  have hInt10 : (1025839288950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1025839288950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9505904558279243808349 : Int) * 1025839288950000000000 = (9505904558279243808349 : Int) * 1025839288950000000000 := rfl
  have hBridge13 : (q11EdgeS002G036082P02U / q11EdgeS002G036082Y) = q11EdgeS002G036082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G036082P02LogK : Int := 2
def q11EdgeS002G036082P02LogDown : Rat := ((989170134927 : Rat) / 1099511627776)
def q11EdgeS002G036082P02LogUp : Rat := ((61823133433 : Rat) / 68719476736)
def q11EdgeS002G036082P02LogY : Rat := ((-110341492849 : Rat) / 2088681762703)
theorem q11EdgeS002G036082P02LogK_exact : logRed q11EdgeS002G036082P02LogArgument = q11EdgeS002G036082P02LogK := by
  have hBridge1 : q11EdgeS002G036082P02LogArgument = N3.frac (91414567717867546937336552213985253042105801) (25402955620278014310395841134808420025000000) := rfl
  have hInt2 : (25402955620278014310395841134808420025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7148902817575555076770184947815709914534201 : Int) * 91414567717867546937336552213985253042105801 + (-25725898611736523520018662726530703719123883 : Int) * 25402955620278014310395841134808420025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G036082P02LogArgument.num = (91414567717867546937336552213985253042105801 : Int) ∧ q11EdgeS002G036082P02LogArgument.den = (25402955620278014310395841134808420025000000 : Nat) := N3.canonical hInt2 (7148902817575555076770184947815709914534201) (-25725898611736523520018662726530703719123883) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 91414567717867546937336552213985253042105801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (91414567717867546937336552213985253042105801 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 91414567717867546937336552213985253042105801 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25402955620278014310395841134808420025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25402955620278014310395841134808420025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25402955620278014310395841134808420025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (101611822481112057241583364539233680100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91414567717867546937336552213985253042105801 : Int) * 1 * (101611822481112057241583364539233680100000000 : Int) = (91414567717867546937336552213985253042105801 : Int) * 25402955620278014310395841134808420025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G036082P02LogArgument / pow2z (2 : Int)) = N3.frac (91414567717867546937336552213985253042105801) (101611822481112057241583364539233680100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (101611822481112057241583364539233680100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101611822481112057241583364539233680099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (91414567717867546937336552213985253042105801 : Int) * 3 ≤ (4 : Int) * 101611822481112057241583364539233680100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132203586770845588154323801514978961273682597 rfl
  have hBridge42 : (q11EdgeS002G036082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (101611822481112057241583364539233680100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101611822481112057241583364539233680099999999 rfl
  have hInt45 : (2 : Int) * 101611822481112057241583364539233680100000000 ≤ (91414567717867546937336552213985253042105801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71020058191378526328842927563488398926317403 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G036082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G036082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G036082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 91414567717867546937336552213985253042105801 : Int) - (Nat.log2 25402955620278014310395841134808420025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G036082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G036082P02LogDown_exact : rdn (q11EdgeS002G036082P02LogArgument / pow2z q11EdgeS002G036082P02LogK) = q11EdgeS002G036082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G036082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G036082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G036082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P02LogArgument = N3.frac (91414567717867546937336552213985253042105801) (25402955620278014310395841134808420025000000) := rfl
  have hInt10 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101611822481112057241583364539233680100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91414567717867546937336552213985253042105801 : Int) * 1 * (101611822481112057241583364539233680100000000 : Int) = (91414567717867546937336552213985253042105801 : Int) * 25402955620278014310395841134808420025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P02LogArgument / pow2z q11EdgeS002G036082P02LogK) = N3.frac (91414567717867546937336552213985253042105801) (101611822481112057241583364539233680100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101611822481112057241583364539233680100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (989170134927 : Int) * 101611822481112057241583364539233680100000000 ≤ (91414567717867546937336552213985253042105801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91942481971431858350135714685250271622328576 rfl
  have hInt18 : (91414567717867546937336552213985253042105801 : Int) * 1099511627776 < ((989170134927 : Int)+1) * 101611822481112057241583364539233680100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9669340509680198891447649853983408477671423 rfl
  have hBridge19 : (rdn (q11EdgeS002G036082P02LogArgument / pow2z q11EdgeS002G036082P02LogK)) = N3.frac (989170134927) 1099511627776 := root129_rdn_cert (989170134927 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G036082P02LogDown = N3.frac (989170134927) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (989170134927 : Int) * 1099511627776 = (989170134927 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G036082P02LogArgument / pow2z q11EdgeS002G036082P02LogK)) = q11EdgeS002G036082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G036082P02LogUp_exact : rup (q11EdgeS002G036082P02LogArgument / pow2z q11EdgeS002G036082P02LogK) = q11EdgeS002G036082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G036082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G036082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G036082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P02LogArgument = N3.frac (91414567717867546937336552213985253042105801) (25402955620278014310395841134808420025000000) := rfl
  have hInt10 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101611822481112057241583364539233680100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91414567717867546937336552213985253042105801 : Int) * 1 * (101611822481112057241583364539233680100000000 : Int) = (91414567717867546937336552213985253042105801 : Int) * 25402955620278014310395841134808420025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P02LogArgument / pow2z q11EdgeS002G036082P02LogK) = N3.frac (91414567717867546937336552213985253042105801) (101611822481112057241583364539233680100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101611822481112057241583364539233680100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((989170134928 : Int)-1) * 101611822481112057241583364539233680100000000 < (91414567717867546937336552213985253042105801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91942481971431858350135714685250271622328575 rfl
  have hInt18 : (91414567717867546937336552213985253042105801 : Int) * 1099511627776 ≤ (989170134928 : Int) * 101611822481112057241583364539233680100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9669340509680198891447649853983408477671424 rfl
  have hBridge19 : (rup (q11EdgeS002G036082P02LogArgument / pow2z q11EdgeS002G036082P02LogK)) = N3.frac (989170134928) 1099511627776 := root129_rup_cert (989170134928 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G036082P02LogUp = N3.frac (61823133433) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (989170134928 : Int) * 68719476736 = (61823133433 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G036082P02LogArgument / pow2z q11EdgeS002G036082P02LogK)) = q11EdgeS002G036082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G036082P02LogY_exact : logCoordinate q11EdgeS002G036082P02LogDown = q11EdgeS002G036082P02LogY := by
  have hBridge1 : q11EdgeS002G036082P02LogDown = N3.frac (989170134927) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((989170134927 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-110341492849 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G036082P02LogDown - (1 : Rat)) = N3.frac (-110341492849) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((989170134927 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2088681762703 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G036082P02LogDown + (1 : Rat)) = N3.frac (2088681762703) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2088681762703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2088681762703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-110341492849 : Int) * 1099511627776 * (2088681762703 : Int) = (-110341492849 : Int) * 1099511627776 * (2088681762703 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G036082P02LogDown - (1 : Rat)) / (q11EdgeS002G036082P02LogDown + (1 : Rat))) = N3.frac (-110341492849) (2088681762703) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G036082P02LogDown = ((q11EdgeS002G036082P02LogDown - (1 : Rat)) / (q11EdgeS002G036082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G036082P02LogDown = N3.frac (-110341492849) (2088681762703) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G036082P02LogY = N3.frac (-110341492849) (2088681762703) := rfl
  have hInt23 : (2088681762703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2088681762703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-110341492849 : Int) * 2088681762703 = (-110341492849 : Int) * 2088681762703 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G036082P02LogDown = q11EdgeS002G036082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G036082P02LogH0 : Rat := ((782947153245450634218757577658503713222849518868739698681001703032500601899211383316725788240325228484897092685909238526472116 : Rat) / 782218253296475045082419153092209914745403724681496190262407684253424343105585494998848652311659133584205403263353505733274255)
def q11EdgeS002G036082P02LogH1 : Rat := ((59867374030887176669186793613185484513351601224405033234380267832326968170701223022172298127016453061 : Rat) / 179301282792097588022388140037254997310816611920083296744628346044655577683554233753385904024664451695)
def q11EdgeS002G036082P02LogH2 : Rat := ((8236365386572953258050742905311383463290154628028860248231566703934289889696 : Rat) / 41099718493409677231418805973913006951895493690219489969353417323730946827855)
def q11EdgeS002G036082P02LogH3 : Rat := ((1888287501735262904641754832748948644149891166313775 : Rat) / 13189317820300376699059282631753544610068484869954933)
def q11EdgeS002G036082P02LogH4 : Rat := ((48098083769726536483759508 : Rat) / 431896559078963008984754691)
def q11EdgeS002G036082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G036082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G036082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G036082P02LogP1 : Rat := ((12175245044145918136801 : Rat) / 4362591505848111201866209)
def q11EdgeS002G036082P02LogP2 : Rat := ((148236591884999740079853470631135475350513601 : Rat) / 19032204646898090474833019670640035512364336031681)
def q11EdgeS002G036082P02LogP3 : Rat := ((1804816830708924110642113531080753249745513545532003851056329130401 : Rat) / 83029734330120560063472335300834357478576754929736343372431146108547367329)
def q11EdgeS002G036082P02LogP4 : Rat := ((21974087173679970793871632473164484149930972574547889394935422890009701245050734485987201 : Rat) / 362224813721409268732097252600515146082457801858754134837633022312435510471826734855325058635685761)
def q11EdgeS002G036082P02LogP5 : Rat := ((267539895960977449508436472265979194082916035939928334747187524337090776349549806941568009521593652813053084001 : Rat) / 1580238895548434434509937683014565484334148938750497354065470069198837056778960595957270004670018451685263440936067688350049)
def q11EdgeS002G036082P02LogP6 : Rat := ((3257363792410205232661910609980254735928862586146149011215146993991570091054188827338211609640790792620798392686799319433732862420801 : Rat) / 6893936782930400688981846409394819111081427785475830566747155506108526315368571725851688376049175512720899072340919409210432525027389022056856594241)
theorem q11EdgeS002G036082P02LogH6_exact : hsum (q11EdgeS002G036082P02LogY ^ 2) 6 0 = q11EdgeS002G036082P02LogH6 := by
  have hBridge1 : q11EdgeS002G036082P02LogY = N3.frac (-110341492849) (2088681762703) := rfl
  have hInt2 : (2088681762703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2088681762703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4362591505848111201866209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-110341492849 : Int) * (-110341492849 : Int) * (4362591505848111201866209 : Int) = (12175245044145918136801 : Int) * 2088681762703 * 2088681762703 := rfl
  have hBridge6 : (q11EdgeS002G036082P02LogY * q11EdgeS002G036082P02LogY) = N3.frac (12175245044145918136801) (4362591505848111201866209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P02LogY ^ 2) = (q11EdgeS002G036082P02LogY * q11EdgeS002G036082P02LogY) := pow_two q11EdgeS002G036082P02LogY
  have hBridge8 : (q11EdgeS002G036082P02LogY ^ 2) = N3.frac (12175245044145918136801) (4362591505848111201866209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G036082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G036082P02LogH5_exact : hsum (q11EdgeS002G036082P02LogY ^ 2) 5 1 = q11EdgeS002G036082P02LogH5 := by
  have hBridge1 : q11EdgeS002G036082P02LogY = N3.frac (-110341492849) (2088681762703) := rfl
  have hInt2 : (2088681762703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2088681762703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4362591505848111201866209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-110341492849 : Int) * (-110341492849 : Int) * (4362591505848111201866209 : Int) = (12175245044145918136801 : Int) * 2088681762703 * 2088681762703 := rfl
  have hBridge6 : (q11EdgeS002G036082P02LogY * q11EdgeS002G036082P02LogY) = N3.frac (12175245044145918136801) (4362591505848111201866209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P02LogY ^ 2) = (q11EdgeS002G036082P02LogY * q11EdgeS002G036082P02LogY) := pow_two q11EdgeS002G036082P02LogY
  have hBridge8 : (q11EdgeS002G036082P02LogY ^ 2) = N3.frac (12175245044145918136801) (4362591505848111201866209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4362591505848111201866209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12175245044145918136801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4362591505848111201866209 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G036082P02LogY ^ 2) * q11EdgeS002G036082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G036082P02LogY ^ 2) * q11EdgeS002G036082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G036082P02LogY ^ 2) * q11EdgeS002G036082P02LogH6)) = q11EdgeS002G036082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P02LogY ^ 2) 5 0 q11EdgeS002G036082P02LogH6 q11EdgeS002G036082P02LogH5 q11EdgeS002G036082P02LogH6_exact hBridge32
theorem q11EdgeS002G036082P02LogH4_exact : hsum (q11EdgeS002G036082P02LogY ^ 2) 4 2 = q11EdgeS002G036082P02LogH4 := by
  have hBridge1 : q11EdgeS002G036082P02LogY = N3.frac (-110341492849) (2088681762703) := rfl
  have hInt2 : (2088681762703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2088681762703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4362591505848111201866209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-110341492849 : Int) * (-110341492849 : Int) * (4362591505848111201866209 : Int) = (12175245044145918136801 : Int) * 2088681762703 * 2088681762703 := rfl
  have hBridge6 : (q11EdgeS002G036082P02LogY * q11EdgeS002G036082P02LogY) = N3.frac (12175245044145918136801) (4362591505848111201866209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P02LogY ^ 2) = (q11EdgeS002G036082P02LogY * q11EdgeS002G036082P02LogY) := pow_two q11EdgeS002G036082P02LogY
  have hBridge8 : (q11EdgeS002G036082P02LogY ^ 2) = N3.frac (12175245044145918136801) (4362591505848111201866209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P02LogH4 = N3.frac (48098083769726536483759508) (431896559078963008984754691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4362591505848111201866209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47988506564329223220528299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12175245044145918136801 : Int) * (1 : Int) * (47988506564329223220528299 : Int) = (12175245044145918136801 : Int) * 4362591505848111201866209 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G036082P02LogY ^ 2) * q11EdgeS002G036082P02LogH5) = N3.frac (12175245044145918136801) (47988506564329223220528299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47988506564329223220528299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (431896559078963008984754691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47988506564329223220528299 + (12175245044145918136801 : Int) * 9) * (431896559078963008984754691 : Int) = (48098083769726536483759508 : Int) * 9 * 47988506564329223220528299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G036082P02LogY ^ 2) * q11EdgeS002G036082P02LogH5)) = N3.frac (48098083769726536483759508) (431896559078963008984754691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (431896559078963008984754691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (431896559078963008984754691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48098083769726536483759508 : Int) * 431896559078963008984754691 = (48098083769726536483759508 : Int) * 431896559078963008984754691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G036082P02LogY ^ 2) * q11EdgeS002G036082P02LogH5)) = q11EdgeS002G036082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P02LogY ^ 2) 4 1 q11EdgeS002G036082P02LogH5 q11EdgeS002G036082P02LogH4 q11EdgeS002G036082P02LogH5_exact hBridge32
theorem q11EdgeS002G036082P02LogH3_exact : hsum (q11EdgeS002G036082P02LogY ^ 2) 3 3 = q11EdgeS002G036082P02LogH3 := by
  have hBridge1 : q11EdgeS002G036082P02LogY = N3.frac (-110341492849) (2088681762703) := rfl
  have hInt2 : (2088681762703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2088681762703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4362591505848111201866209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-110341492849 : Int) * (-110341492849 : Int) * (4362591505848111201866209 : Int) = (12175245044145918136801 : Int) * 2088681762703 * 2088681762703 := rfl
  have hBridge6 : (q11EdgeS002G036082P02LogY * q11EdgeS002G036082P02LogY) = N3.frac (12175245044145918136801) (4362591505848111201866209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P02LogY ^ 2) = (q11EdgeS002G036082P02LogY * q11EdgeS002G036082P02LogY) := pow_two q11EdgeS002G036082P02LogY
  have hBridge8 : (q11EdgeS002G036082P02LogY ^ 2) = N3.frac (12175245044145918136801) (4362591505848111201866209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P02LogH3 = N3.frac (1888287501735262904641754832748948644149891166313775) (13189317820300376699059282631753544610068484869954933) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P02LogH4 = N3.frac (48098083769726536483759508) (431896559078963008984754691) := rfl
  have hInt19 : (4362591505848111201866209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (431896559078963008984754691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1884188260042910957008468947393363515724069267136419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12175245044145918136801 : Int) * (48098083769726536483759508 : Int) * (1884188260042910957008468947393363515724069267136419 : Int) = (585605956050278233326555050797875489403128453908 : Int) * 4362591505848111201866209 * 431896559078963008984754691 := rfl
  have hBridge23 : ((q11EdgeS002G036082P02LogY ^ 2) * q11EdgeS002G036082P02LogH4) = N3.frac (585605956050278233326555050797875489403128453908) (1884188260042910957008468947393363515724069267136419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1884188260042910957008468947393363515724069267136419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13189317820300376699059282631753544610068484869954933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1884188260042910957008468947393363515724069267136419 + (585605956050278233326555050797875489403128453908 : Int) * 7) * (13189317820300376699059282631753544610068484869954933 : Int) = (1888287501735262904641754832748948644149891166313775 : Int) * 7 * 1884188260042910957008468947393363515724069267136419 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G036082P02LogY ^ 2) * q11EdgeS002G036082P02LogH4)) = N3.frac (1888287501735262904641754832748948644149891166313775) (13189317820300376699059282631753544610068484869954933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13189317820300376699059282631753544610068484869954933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13189317820300376699059282631753544610068484869954933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1888287501735262904641754832748948644149891166313775 : Int) * 13189317820300376699059282631753544610068484869954933 = (1888287501735262904641754832748948644149891166313775 : Int) * 13189317820300376699059282631753544610068484869954933 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G036082P02LogY ^ 2) * q11EdgeS002G036082P02LogH4)) = q11EdgeS002G036082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P02LogY ^ 2) 3 2 q11EdgeS002G036082P02LogH4 q11EdgeS002G036082P02LogH3 q11EdgeS002G036082P02LogH4_exact hBridge32
theorem q11EdgeS002G036082P02LogH2_exact : hsum (q11EdgeS002G036082P02LogY ^ 2) 2 4 = q11EdgeS002G036082P02LogH2 := by
  have hBridge1 : q11EdgeS002G036082P02LogY = N3.frac (-110341492849) (2088681762703) := rfl
  have hInt2 : (2088681762703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2088681762703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4362591505848111201866209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-110341492849 : Int) * (-110341492849 : Int) * (4362591505848111201866209 : Int) = (12175245044145918136801 : Int) * 2088681762703 * 2088681762703 := rfl
  have hBridge6 : (q11EdgeS002G036082P02LogY * q11EdgeS002G036082P02LogY) = N3.frac (12175245044145918136801) (4362591505848111201866209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P02LogY ^ 2) = (q11EdgeS002G036082P02LogY * q11EdgeS002G036082P02LogY) := pow_two q11EdgeS002G036082P02LogY
  have hBridge8 : (q11EdgeS002G036082P02LogY ^ 2) = N3.frac (12175245044145918136801) (4362591505848111201866209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P02LogH2 = N3.frac (8236365386572953258050742905311383463290154628028860248231566703934289889696) (41099718493409677231418805973913006951895493690219489969353417323730946827855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P02LogH3 = N3.frac (1888287501735262904641754832748948644149891166313775) (13189317820300376699059282631753544610068484869954933) := rfl
  have hInt19 : (4362591505848111201866209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13189317820300376699059282631753544610068484869954933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8219943698681935446283761194782601390379098738043897993870683464746189365571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12175245044145918136801 : Int) * (1888287501735262904641754832748948644149891166313775 : Int) * (8219943698681935446283761194782601390379098738043897993870683464746189365571 : Int) = (3284337578203562353396342105756414582211177996992450872176647837620104825 : Int) * 4362591505848111201866209 * 13189317820300376699059282631753544610068484869954933 := rfl
  have hBridge23 : ((q11EdgeS002G036082P02LogY ^ 2) * q11EdgeS002G036082P02LogH3) = N3.frac (3284337578203562353396342105756414582211177996992450872176647837620104825) (8219943698681935446283761194782601390379098738043897993870683464746189365571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8219943698681935446283761194782601390379098738043897993870683464746189365571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41099718493409677231418805973913006951895493690219489969353417323730946827855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8219943698681935446283761194782601390379098738043897993870683464746189365571 + (3284337578203562353396342105756414582211177996992450872176647837620104825 : Int) * 5) * (41099718493409677231418805973913006951895493690219489969353417323730946827855 : Int) = (8236365386572953258050742905311383463290154628028860248231566703934289889696 : Int) * 5 * 8219943698681935446283761194782601390379098738043897993870683464746189365571 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G036082P02LogY ^ 2) * q11EdgeS002G036082P02LogH3)) = N3.frac (8236365386572953258050742905311383463290154628028860248231566703934289889696) (41099718493409677231418805973913006951895493690219489969353417323730946827855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41099718493409677231418805973913006951895493690219489969353417323730946827855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41099718493409677231418805973913006951895493690219489969353417323730946827855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8236365386572953258050742905311383463290154628028860248231566703934289889696 : Int) * 41099718493409677231418805973913006951895493690219489969353417323730946827855 = (8236365386572953258050742905311383463290154628028860248231566703934289889696 : Int) * 41099718493409677231418805973913006951895493690219489969353417323730946827855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G036082P02LogY ^ 2) * q11EdgeS002G036082P02LogH3)) = q11EdgeS002G036082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P02LogY ^ 2) 2 3 q11EdgeS002G036082P02LogH3 q11EdgeS002G036082P02LogH2 q11EdgeS002G036082P02LogH3_exact hBridge32
theorem q11EdgeS002G036082P02LogH1_exact : hsum (q11EdgeS002G036082P02LogY ^ 2) 1 5 = q11EdgeS002G036082P02LogH1 := by
  have hBridge1 : q11EdgeS002G036082P02LogY = N3.frac (-110341492849) (2088681762703) := rfl
  have hInt2 : (2088681762703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2088681762703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4362591505848111201866209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-110341492849 : Int) * (-110341492849 : Int) * (4362591505848111201866209 : Int) = (12175245044145918136801 : Int) * 2088681762703 * 2088681762703 := rfl
  have hBridge6 : (q11EdgeS002G036082P02LogY * q11EdgeS002G036082P02LogY) = N3.frac (12175245044145918136801) (4362591505848111201866209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P02LogY ^ 2) = (q11EdgeS002G036082P02LogY * q11EdgeS002G036082P02LogY) := pow_two q11EdgeS002G036082P02LogY
  have hBridge8 : (q11EdgeS002G036082P02LogY ^ 2) = N3.frac (12175245044145918136801) (4362591505848111201866209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P02LogH1 = N3.frac (59867374030887176669186793613185484513351601224405033234380267832326968170701223022172298127016453061) (179301282792097588022388140037254997310816611920083296744628346044655577683554233753385904024664451695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P02LogH2 = N3.frac (8236365386572953258050742905311383463290154628028860248231566703934289889696) (41099718493409677231418805973913006951895493690219489969353417323730946827855) := rfl
  have hInt19 : (4362591505848111201866209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41099718493409677231418805973913006951895493690219489969353417323730946827855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (179301282792097588022388140037254997310816611920083296744628346044655577683554233753385904024664451695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12175245044145918136801 : Int) * (8236365386572953258050742905311383463290154628028860248231566703934289889696 : Int) * (179301282792097588022388140037254997310816611920083296744628346044655577683554233753385904024664451695 : Int) = (100279766854647328390746934100485409746063917710600986170819150775108942849811771043663452128302496 : Int) * 4362591505848111201866209 * 41099718493409677231418805973913006951895493690219489969353417323730946827855 := rfl
  have hBridge23 : ((q11EdgeS002G036082P02LogY ^ 2) * q11EdgeS002G036082P02LogH2) = N3.frac (100279766854647328390746934100485409746063917710600986170819150775108942849811771043663452128302496) (179301282792097588022388140037254997310816611920083296744628346044655577683554233753385904024664451695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (179301282792097588022388140037254997310816611920083296744628346044655577683554233753385904024664451695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (179301282792097588022388140037254997310816611920083296744628346044655577683554233753385904024664451695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 179301282792097588022388140037254997310816611920083296744628346044655577683554233753385904024664451695 + (100279766854647328390746934100485409746063917710600986170819150775108942849811771043663452128302496 : Int) * 3) * (179301282792097588022388140037254997310816611920083296744628346044655577683554233753385904024664451695 : Int) = (59867374030887176669186793613185484513351601224405033234380267832326968170701223022172298127016453061 : Int) * 3 * 179301282792097588022388140037254997310816611920083296744628346044655577683554233753385904024664451695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G036082P02LogY ^ 2) * q11EdgeS002G036082P02LogH2)) = N3.frac (59867374030887176669186793613185484513351601224405033234380267832326968170701223022172298127016453061) (179301282792097588022388140037254997310816611920083296744628346044655577683554233753385904024664451695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (179301282792097588022388140037254997310816611920083296744628346044655577683554233753385904024664451695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (179301282792097588022388140037254997310816611920083296744628346044655577683554233753385904024664451695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59867374030887176669186793613185484513351601224405033234380267832326968170701223022172298127016453061 : Int) * 179301282792097588022388140037254997310816611920083296744628346044655577683554233753385904024664451695 = (59867374030887176669186793613185484513351601224405033234380267832326968170701223022172298127016453061 : Int) * 179301282792097588022388140037254997310816611920083296744628346044655577683554233753385904024664451695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G036082P02LogY ^ 2) * q11EdgeS002G036082P02LogH2)) = q11EdgeS002G036082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P02LogY ^ 2) 1 4 q11EdgeS002G036082P02LogH2 q11EdgeS002G036082P02LogH1 q11EdgeS002G036082P02LogH2_exact hBridge32
theorem q11EdgeS002G036082P02LogH0_exact : hsum (q11EdgeS002G036082P02LogY ^ 2) 0 6 = q11EdgeS002G036082P02LogH0 := by
  have hBridge1 : q11EdgeS002G036082P02LogY = N3.frac (-110341492849) (2088681762703) := rfl
  have hInt2 : (2088681762703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2088681762703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4362591505848111201866209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-110341492849 : Int) * (-110341492849 : Int) * (4362591505848111201866209 : Int) = (12175245044145918136801 : Int) * 2088681762703 * 2088681762703 := rfl
  have hBridge6 : (q11EdgeS002G036082P02LogY * q11EdgeS002G036082P02LogY) = N3.frac (12175245044145918136801) (4362591505848111201866209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P02LogY ^ 2) = (q11EdgeS002G036082P02LogY * q11EdgeS002G036082P02LogY) := pow_two q11EdgeS002G036082P02LogY
  have hBridge8 : (q11EdgeS002G036082P02LogY ^ 2) = N3.frac (12175245044145918136801) (4362591505848111201866209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P02LogH0 = N3.frac (782947153245450634218757577658503713222849518868739698681001703032500601899211383316725788240325228484897092685909238526472116) (782218253296475045082419153092209914745403724681496190262407684253424343105585494998848652311659133584205403263353505733274255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P02LogH1 = N3.frac (59867374030887176669186793613185484513351601224405033234380267832326968170701223022172298127016453061) (179301282792097588022388140037254997310816611920083296744628346044655577683554233753385904024664451695) := rfl
  have hInt19 : (4362591505848111201866209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (179301282792097588022388140037254997310816611920083296744628346044655577683554233753385904024664451695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (782218253296475045082419153092209914745403724681496190262407684253424343105585494998848652311659133584205403263353505733274255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12175245044145918136801 : Int) * (59867374030887176669186793613185484513351601224405033234380267832326968170701223022172298127016453061 : Int) * (782218253296475045082419153092209914745403724681496190262407684253424343105585494998848652311659133584205403263353505733274255 : Int) = (728899948975589136338424566293798477445794187243508418594018779076258793625888317877135928666094900691689422555732793197861 : Int) * 4362591505848111201866209 * 179301282792097588022388140037254997310816611920083296744628346044655577683554233753385904024664451695 := rfl
  have hBridge23 : ((q11EdgeS002G036082P02LogY ^ 2) * q11EdgeS002G036082P02LogH1) = N3.frac (728899948975589136338424566293798477445794187243508418594018779076258793625888317877135928666094900691689422555732793197861) (782218253296475045082419153092209914745403724681496190262407684253424343105585494998848652311659133584205403263353505733274255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (782218253296475045082419153092209914745403724681496190262407684253424343105585494998848652311659133584205403263353505733274255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (782218253296475045082419153092209914745403724681496190262407684253424343105585494998848652311659133584205403263353505733274255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 782218253296475045082419153092209914745403724681496190262407684253424343105585494998848652311659133584205403263353505733274255 + (728899948975589136338424566293798477445794187243508418594018779076258793625888317877135928666094900691689422555732793197861 : Int) * 1) * (782218253296475045082419153092209914745403724681496190262407684253424343105585494998848652311659133584205403263353505733274255 : Int) = (782947153245450634218757577658503713222849518868739698681001703032500601899211383316725788240325228484897092685909238526472116 : Int) * 1 * 782218253296475045082419153092209914745403724681496190262407684253424343105585494998848652311659133584205403263353505733274255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G036082P02LogY ^ 2) * q11EdgeS002G036082P02LogH1)) = N3.frac (782947153245450634218757577658503713222849518868739698681001703032500601899211383316725788240325228484897092685909238526472116) (782218253296475045082419153092209914745403724681496190262407684253424343105585494998848652311659133584205403263353505733274255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (782218253296475045082419153092209914745403724681496190262407684253424343105585494998848652311659133584205403263353505733274255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (782218253296475045082419153092209914745403724681496190262407684253424343105585494998848652311659133584205403263353505733274255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (782947153245450634218757577658503713222849518868739698681001703032500601899211383316725788240325228484897092685909238526472116 : Int) * 782218253296475045082419153092209914745403724681496190262407684253424343105585494998848652311659133584205403263353505733274255 = (782947153245450634218757577658503713222849518868739698681001703032500601899211383316725788240325228484897092685909238526472116 : Int) * 782218253296475045082419153092209914745403724681496190262407684253424343105585494998848652311659133584205403263353505733274255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G036082P02LogY ^ 2) * q11EdgeS002G036082P02LogH1)) = q11EdgeS002G036082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P02LogY ^ 2) 0 5 q11EdgeS002G036082P02LogH1 q11EdgeS002G036082P02LogH0 q11EdgeS002G036082P02LogH1_exact hBridge32
theorem q11EdgeS002G036082P02LogP0_exact : (q11EdgeS002G036082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G036082P02LogP0 := by
  have hBridge1 : q11EdgeS002G036082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G036082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G036082P02LogP1_exact : (q11EdgeS002G036082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G036082P02LogP1 := by
  have hBridge1 : q11EdgeS002G036082P02LogP1 = N3.frac (12175245044145918136801) (4362591505848111201866209) := rfl
  have hBridge2 : q11EdgeS002G036082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G036082P02LogY = N3.frac (-110341492849) (2088681762703) := rfl
  have hInt4 : (2088681762703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2088681762703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4362591505848111201866209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-110341492849 : Int) * (-110341492849 : Int) * (4362591505848111201866209 : Int) = (12175245044145918136801 : Int) * 2088681762703 * 2088681762703 := rfl
  have hBridge8 : (q11EdgeS002G036082P02LogY * q11EdgeS002G036082P02LogY) = N3.frac (12175245044145918136801) (4362591505848111201866209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P02LogY ^ 2) = (q11EdgeS002G036082P02LogY * q11EdgeS002G036082P02LogY) := pow_two q11EdgeS002G036082P02LogY
  have hBridge10 : (q11EdgeS002G036082P02LogY ^ 2) = N3.frac (12175245044145918136801) (4362591505848111201866209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4362591505848111201866209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4362591505848111201866209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (12175245044145918136801 : Int) * (4362591505848111201866209 : Int) = (12175245044145918136801 : Int) * 1 * 4362591505848111201866209 := rfl
  have hBridge15 : (q11EdgeS002G036082P02LogP0 * (q11EdgeS002G036082P02LogY ^ 2)) = N3.frac (12175245044145918136801) (4362591505848111201866209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4362591505848111201866209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4362591505848111201866209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12175245044145918136801 : Int) * 4362591505848111201866209 = (12175245044145918136801 : Int) * 4362591505848111201866209 := rfl
  have hBridge19 : (q11EdgeS002G036082P02LogP0 * (q11EdgeS002G036082P02LogY ^ 2)) = q11EdgeS002G036082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P02LogY ^ 2) 0 q11EdgeS002G036082P02LogP0 q11EdgeS002G036082P02LogP1 q11EdgeS002G036082P02LogP0_exact hBridge19
theorem q11EdgeS002G036082P02LogP2_exact : (q11EdgeS002G036082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G036082P02LogP2 := by
  have hBridge1 : q11EdgeS002G036082P02LogP2 = N3.frac (148236591884999740079853470631135475350513601) (19032204646898090474833019670640035512364336031681) := rfl
  have hBridge2 : q11EdgeS002G036082P02LogP1 = N3.frac (12175245044145918136801) (4362591505848111201866209) := rfl
  have hBridge3 : q11EdgeS002G036082P02LogY = N3.frac (-110341492849) (2088681762703) := rfl
  have hInt4 : (2088681762703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2088681762703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4362591505848111201866209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-110341492849 : Int) * (-110341492849 : Int) * (4362591505848111201866209 : Int) = (12175245044145918136801 : Int) * 2088681762703 * 2088681762703 := rfl
  have hBridge8 : (q11EdgeS002G036082P02LogY * q11EdgeS002G036082P02LogY) = N3.frac (12175245044145918136801) (4362591505848111201866209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P02LogY ^ 2) = (q11EdgeS002G036082P02LogY * q11EdgeS002G036082P02LogY) := pow_two q11EdgeS002G036082P02LogY
  have hBridge10 : (q11EdgeS002G036082P02LogY ^ 2) = N3.frac (12175245044145918136801) (4362591505848111201866209) := hBridge9.trans hBridge8
  have hInt11 : (4362591505848111201866209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4362591505848111201866209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19032204646898090474833019670640035512364336031681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12175245044145918136801 : Int) * (12175245044145918136801 : Int) * (19032204646898090474833019670640035512364336031681 : Int) = (148236591884999740079853470631135475350513601 : Int) * 4362591505848111201866209 * 4362591505848111201866209 := rfl
  have hBridge15 : (q11EdgeS002G036082P02LogP1 * (q11EdgeS002G036082P02LogY ^ 2)) = N3.frac (148236591884999740079853470631135475350513601) (19032204646898090474833019670640035512364336031681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19032204646898090474833019670640035512364336031681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19032204646898090474833019670640035512364336031681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (148236591884999740079853470631135475350513601 : Int) * 19032204646898090474833019670640035512364336031681 = (148236591884999740079853470631135475350513601 : Int) * 19032204646898090474833019670640035512364336031681 := rfl
  have hBridge19 : (q11EdgeS002G036082P02LogP1 * (q11EdgeS002G036082P02LogY ^ 2)) = q11EdgeS002G036082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P02LogY ^ 2) 1 q11EdgeS002G036082P02LogP1 q11EdgeS002G036082P02LogP2 q11EdgeS002G036082P02LogP1_exact hBridge19
theorem q11EdgeS002G036082P02LogP3_exact : (q11EdgeS002G036082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G036082P02LogP3 := by
  have hBridge1 : q11EdgeS002G036082P02LogP3 = N3.frac (1804816830708924110642113531080753249745513545532003851056329130401) (83029734330120560063472335300834357478576754929736343372431146108547367329) := rfl
  have hBridge2 : q11EdgeS002G036082P02LogP2 = N3.frac (148236591884999740079853470631135475350513601) (19032204646898090474833019670640035512364336031681) := rfl
  have hBridge3 : q11EdgeS002G036082P02LogY = N3.frac (-110341492849) (2088681762703) := rfl
  have hInt4 : (2088681762703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2088681762703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4362591505848111201866209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-110341492849 : Int) * (-110341492849 : Int) * (4362591505848111201866209 : Int) = (12175245044145918136801 : Int) * 2088681762703 * 2088681762703 := rfl
  have hBridge8 : (q11EdgeS002G036082P02LogY * q11EdgeS002G036082P02LogY) = N3.frac (12175245044145918136801) (4362591505848111201866209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P02LogY ^ 2) = (q11EdgeS002G036082P02LogY * q11EdgeS002G036082P02LogY) := pow_two q11EdgeS002G036082P02LogY
  have hBridge10 : (q11EdgeS002G036082P02LogY ^ 2) = N3.frac (12175245044145918136801) (4362591505848111201866209) := hBridge9.trans hBridge8
  have hInt11 : (19032204646898090474833019670640035512364336031681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4362591505848111201866209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (83029734330120560063472335300834357478576754929736343372431146108547367329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (148236591884999740079853470631135475350513601 : Int) * (12175245044145918136801 : Int) * (83029734330120560063472335300834357478576754929736343372431146108547367329 : Int) = (1804816830708924110642113531080753249745513545532003851056329130401 : Int) * 19032204646898090474833019670640035512364336031681 * 4362591505848111201866209 := rfl
  have hBridge15 : (q11EdgeS002G036082P02LogP2 * (q11EdgeS002G036082P02LogY ^ 2)) = N3.frac (1804816830708924110642113531080753249745513545532003851056329130401) (83029734330120560063472335300834357478576754929736343372431146108547367329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (83029734330120560063472335300834357478576754929736343372431146108547367329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (83029734330120560063472335300834357478576754929736343372431146108547367329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1804816830708924110642113531080753249745513545532003851056329130401 : Int) * 83029734330120560063472335300834357478576754929736343372431146108547367329 = (1804816830708924110642113531080753249745513545532003851056329130401 : Int) * 83029734330120560063472335300834357478576754929736343372431146108547367329 := rfl
  have hBridge19 : (q11EdgeS002G036082P02LogP2 * (q11EdgeS002G036082P02LogY ^ 2)) = q11EdgeS002G036082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P02LogY ^ 2) 2 q11EdgeS002G036082P02LogP2 q11EdgeS002G036082P02LogP3 q11EdgeS002G036082P02LogP2_exact hBridge19
theorem q11EdgeS002G036082P02LogP4_exact : (q11EdgeS002G036082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G036082P02LogP4 := by
  have hBridge1 : q11EdgeS002G036082P02LogP4 = N3.frac (21974087173679970793871632473164484149930972574547889394935422890009701245050734485987201) (362224813721409268732097252600515146082457801858754134837633022312435510471826734855325058635685761) := rfl
  have hBridge2 : q11EdgeS002G036082P02LogP3 = N3.frac (1804816830708924110642113531080753249745513545532003851056329130401) (83029734330120560063472335300834357478576754929736343372431146108547367329) := rfl
  have hBridge3 : q11EdgeS002G036082P02LogY = N3.frac (-110341492849) (2088681762703) := rfl
  have hInt4 : (2088681762703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2088681762703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4362591505848111201866209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-110341492849 : Int) * (-110341492849 : Int) * (4362591505848111201866209 : Int) = (12175245044145918136801 : Int) * 2088681762703 * 2088681762703 := rfl
  have hBridge8 : (q11EdgeS002G036082P02LogY * q11EdgeS002G036082P02LogY) = N3.frac (12175245044145918136801) (4362591505848111201866209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P02LogY ^ 2) = (q11EdgeS002G036082P02LogY * q11EdgeS002G036082P02LogY) := pow_two q11EdgeS002G036082P02LogY
  have hBridge10 : (q11EdgeS002G036082P02LogY ^ 2) = N3.frac (12175245044145918136801) (4362591505848111201866209) := hBridge9.trans hBridge8
  have hInt11 : (83029734330120560063472335300834357478576754929736343372431146108547367329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4362591505848111201866209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (362224813721409268732097252600515146082457801858754134837633022312435510471826734855325058635685761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1804816830708924110642113531080753249745513545532003851056329130401 : Int) * (12175245044145918136801 : Int) * (362224813721409268732097252600515146082457801858754134837633022312435510471826734855325058635685761 : Int) = (21974087173679970793871632473164484149930972574547889394935422890009701245050734485987201 : Int) * 83029734330120560063472335300834357478576754929736343372431146108547367329 * 4362591505848111201866209 := rfl
  have hBridge15 : (q11EdgeS002G036082P02LogP3 * (q11EdgeS002G036082P02LogY ^ 2)) = N3.frac (21974087173679970793871632473164484149930972574547889394935422890009701245050734485987201) (362224813721409268732097252600515146082457801858754134837633022312435510471826734855325058635685761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (362224813721409268732097252600515146082457801858754134837633022312435510471826734855325058635685761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (362224813721409268732097252600515146082457801858754134837633022312435510471826734855325058635685761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21974087173679970793871632473164484149930972574547889394935422890009701245050734485987201 : Int) * 362224813721409268732097252600515146082457801858754134837633022312435510471826734855325058635685761 = (21974087173679970793871632473164484149930972574547889394935422890009701245050734485987201 : Int) * 362224813721409268732097252600515146082457801858754134837633022312435510471826734855325058635685761 := rfl
  have hBridge19 : (q11EdgeS002G036082P02LogP3 * (q11EdgeS002G036082P02LogY ^ 2)) = q11EdgeS002G036082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P02LogY ^ 2) 3 q11EdgeS002G036082P02LogP3 q11EdgeS002G036082P02LogP4 q11EdgeS002G036082P02LogP3_exact hBridge19
theorem q11EdgeS002G036082P02LogP5_exact : (q11EdgeS002G036082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G036082P02LogP5 := by
  have hBridge1 : q11EdgeS002G036082P02LogP5 = N3.frac (267539895960977449508436472265979194082916035939928334747187524337090776349549806941568009521593652813053084001) (1580238895548434434509937683014565484334148938750497354065470069198837056778960595957270004670018451685263440936067688350049) := rfl
  have hBridge2 : q11EdgeS002G036082P02LogP4 = N3.frac (21974087173679970793871632473164484149930972574547889394935422890009701245050734485987201) (362224813721409268732097252600515146082457801858754134837633022312435510471826734855325058635685761) := rfl
  have hBridge3 : q11EdgeS002G036082P02LogY = N3.frac (-110341492849) (2088681762703) := rfl
  have hInt4 : (2088681762703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2088681762703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4362591505848111201866209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-110341492849 : Int) * (-110341492849 : Int) * (4362591505848111201866209 : Int) = (12175245044145918136801 : Int) * 2088681762703 * 2088681762703 := rfl
  have hBridge8 : (q11EdgeS002G036082P02LogY * q11EdgeS002G036082P02LogY) = N3.frac (12175245044145918136801) (4362591505848111201866209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P02LogY ^ 2) = (q11EdgeS002G036082P02LogY * q11EdgeS002G036082P02LogY) := pow_two q11EdgeS002G036082P02LogY
  have hBridge10 : (q11EdgeS002G036082P02LogY ^ 2) = N3.frac (12175245044145918136801) (4362591505848111201866209) := hBridge9.trans hBridge8
  have hInt11 : (362224813721409268732097252600515146082457801858754134837633022312435510471826734855325058635685761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4362591505848111201866209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1580238895548434434509937683014565484334148938750497354065470069198837056778960595957270004670018451685263440936067688350049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21974087173679970793871632473164484149930972574547889394935422890009701245050734485987201 : Int) * (12175245044145918136801 : Int) * (1580238895548434434509937683014565484334148938750497354065470069198837056778960595957270004670018451685263440936067688350049 : Int) = (267539895960977449508436472265979194082916035939928334747187524337090776349549806941568009521593652813053084001 : Int) * 362224813721409268732097252600515146082457801858754134837633022312435510471826734855325058635685761 * 4362591505848111201866209 := rfl
  have hBridge15 : (q11EdgeS002G036082P02LogP4 * (q11EdgeS002G036082P02LogY ^ 2)) = N3.frac (267539895960977449508436472265979194082916035939928334747187524337090776349549806941568009521593652813053084001) (1580238895548434434509937683014565484334148938750497354065470069198837056778960595957270004670018451685263440936067688350049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1580238895548434434509937683014565484334148938750497354065470069198837056778960595957270004670018451685263440936067688350049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1580238895548434434509937683014565484334148938750497354065470069198837056778960595957270004670018451685263440936067688350049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (267539895960977449508436472265979194082916035939928334747187524337090776349549806941568009521593652813053084001 : Int) * 1580238895548434434509937683014565484334148938750497354065470069198837056778960595957270004670018451685263440936067688350049 = (267539895960977449508436472265979194082916035939928334747187524337090776349549806941568009521593652813053084001 : Int) * 1580238895548434434509937683014565484334148938750497354065470069198837056778960595957270004670018451685263440936067688350049 := rfl
  have hBridge19 : (q11EdgeS002G036082P02LogP4 * (q11EdgeS002G036082P02LogY ^ 2)) = q11EdgeS002G036082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P02LogY ^ 2) 4 q11EdgeS002G036082P02LogP4 q11EdgeS002G036082P02LogP5 q11EdgeS002G036082P02LogP4_exact hBridge19
theorem q11EdgeS002G036082P02LogP6_exact : (q11EdgeS002G036082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G036082P02LogP6 := by
  have hBridge1 : q11EdgeS002G036082P02LogP6 = N3.frac (3257363792410205232661910609980254735928862586146149011215146993991570091054188827338211609640790792620798392686799319433732862420801) (6893936782930400688981846409394819111081427785475830566747155506108526315368571725851688376049175512720899072340919409210432525027389022056856594241) := rfl
  have hBridge2 : q11EdgeS002G036082P02LogP5 = N3.frac (267539895960977449508436472265979194082916035939928334747187524337090776349549806941568009521593652813053084001) (1580238895548434434509937683014565484334148938750497354065470069198837056778960595957270004670018451685263440936067688350049) := rfl
  have hBridge3 : q11EdgeS002G036082P02LogY = N3.frac (-110341492849) (2088681762703) := rfl
  have hInt4 : (2088681762703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2088681762703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4362591505848111201866209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-110341492849 : Int) * (-110341492849 : Int) * (4362591505848111201866209 : Int) = (12175245044145918136801 : Int) * 2088681762703 * 2088681762703 := rfl
  have hBridge8 : (q11EdgeS002G036082P02LogY * q11EdgeS002G036082P02LogY) = N3.frac (12175245044145918136801) (4362591505848111201866209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P02LogY ^ 2) = (q11EdgeS002G036082P02LogY * q11EdgeS002G036082P02LogY) := pow_two q11EdgeS002G036082P02LogY
  have hBridge10 : (q11EdgeS002G036082P02LogY ^ 2) = N3.frac (12175245044145918136801) (4362591505848111201866209) := hBridge9.trans hBridge8
  have hInt11 : (1580238895548434434509937683014565484334148938750497354065470069198837056778960595957270004670018451685263440936067688350049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4362591505848111201866209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6893936782930400688981846409394819111081427785475830566747155506108526315368571725851688376049175512720899072340919409210432525027389022056856594241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (267539895960977449508436472265979194082916035939928334747187524337090776349549806941568009521593652813053084001 : Int) * (12175245044145918136801 : Int) * (6893936782930400688981846409394819111081427785475830566747155506108526315368571725851688376049175512720899072340919409210432525027389022056856594241 : Int) = (3257363792410205232661910609980254735928862586146149011215146993991570091054188827338211609640790792620798392686799319433732862420801 : Int) * 1580238895548434434509937683014565484334148938750497354065470069198837056778960595957270004670018451685263440936067688350049 * 4362591505848111201866209 := rfl
  have hBridge15 : (q11EdgeS002G036082P02LogP5 * (q11EdgeS002G036082P02LogY ^ 2)) = N3.frac (3257363792410205232661910609980254735928862586146149011215146993991570091054188827338211609640790792620798392686799319433732862420801) (6893936782930400688981846409394819111081427785475830566747155506108526315368571725851688376049175512720899072340919409210432525027389022056856594241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6893936782930400688981846409394819111081427785475830566747155506108526315368571725851688376049175512720899072340919409210432525027389022056856594241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6893936782930400688981846409394819111081427785475830566747155506108526315368571725851688376049175512720899072340919409210432525027389022056856594241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3257363792410205232661910609980254735928862586146149011215146993991570091054188827338211609640790792620798392686799319433732862420801 : Int) * 6893936782930400688981846409394819111081427785475830566747155506108526315368571725851688376049175512720899072340919409210432525027389022056856594241 = (3257363792410205232661910609980254735928862586146149011215146993991570091054188827338211609640790792620798392686799319433732862420801 : Int) * 6893936782930400688981846409394819111081427785475830566747155506108526315368571725851688376049175512720899072340919409210432525027389022056856594241 := rfl
  have hBridge19 : (q11EdgeS002G036082P02LogP5 * (q11EdgeS002G036082P02LogY ^ 2)) = q11EdgeS002G036082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P02LogY ^ 2) 5 q11EdgeS002G036082P02LogP5 q11EdgeS002G036082P02LogP6 q11EdgeS002G036082P02LogP5_exact hBridge19
def q11EdgeS002G036082P02LogPositive : QI := ⟨((1407967871859 : Rat) / 1099511627776), ((1407967871861 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G036082P02LogPositive_exact : logPos q11EdgeS002G036082P02LogArgument q11EdgeS002G036082P02LogK = q11EdgeS002G036082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G036082P02LogArgument q11EdgeS002G036082P02LogK q11EdgeS002G036082P02LogDown q11EdgeS002G036082P02LogUp q11EdgeS002G036082P02LogY q11EdgeS002G036082P02LogH0 q11EdgeS002G036082P02LogP6 q11EdgeS002G036082P02LogPositive
    q11EdgeS002G036082P02LogDown_exact q11EdgeS002G036082P02LogUp_exact q11EdgeS002G036082P02LogY_exact q11EdgeS002G036082P02LogH0_exact q11EdgeS002G036082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P02LogDown = N3.frac (989170134927) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G036082P02LogUp = N3.frac (61823133433) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G036082P02LogY = N3.frac (-110341492849) (2088681762703) := rfl
  have hBridge7 : q11EdgeS002G036082P02LogH0 = N3.frac (782947153245450634218757577658503713222849518868739698681001703032500601899211383316725788240325228484897092685909238526472116) (782218253296475045082419153092209914745403724681496190262407684253424343105585494998848652311659133584205403263353505733274255) := rfl
  have hBridge8 : q11EdgeS002G036082P02LogP6 = N3.frac (3257363792410205232661910609980254735928862586146149011215146993991570091054188827338211609640790792620798392686799319433732862420801) (6893936782930400688981846409394819111081427785475830566747155506108526315368571725851688376049175512720899072340919409210432525027389022056856594241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (989170134927 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 989170134926 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G036082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2088681762703 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2088681762702 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-110341492849 : Int) * 1 < (0 : Int) * 2088681762703 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110341492848 rfl
  have hBridge16 : q11EdgeS002G036082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G036082P02LogY) = N3.frac (110341492849) (2088681762703) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-110341492849) (2088681762703))
  have hInt18 : (2088681762703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (782218253296475045082419153092209914745403724681496190262407684253424343105585494998848652311659133584205403263353505733274255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1633805000113743237619198628596125417828123203135129169924664746063254613521624176939063994065832174853147887967718148877989887493129111265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-110341492849 : Int) * (782947153245450634218757577658503713222849518868739698681001703032500601899211383316725788240325228484897092685909238526472116 : Int) * (1633805000113743237619198628596125417828123203135129169924664746063254613521624176939063994065832174853147887967718148877989887493129111265 : Int) = (-86391557710977798297431553956870349636618996929658132031652164147317486779050028670981896465213734492300563657103144445931758284811898484 : Int) * 2088681762703 * 782218253296475045082419153092209914745403724681496190262407684253424343105585494998848652311659133584205403263353505733274255 := rfl
  have hBridge22 : (q11EdgeS002G036082P02LogY * q11EdgeS002G036082P02LogH0) = N3.frac (-86391557710977798297431553956870349636618996929658132031652164147317486779050028670981896465213734492300563657103144445931758284811898484) (1633805000113743237619198628596125417828123203135129169924664746063254613521624176939063994065832174853147887967718148877989887493129111265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1633805000113743237619198628596125417828123203135129169924664746063254613521624176939063994065832174853147887967718148877989887493129111265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1633805000113743237619198628596125417828123203135129169924664746063254613521624176939063994065832174853147887967718148877989887493129111265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-86391557710977798297431553956870349636618996929658132031652164147317486779050028670981896465213734492300563657103144445931758284811898484 : Int) * (1633805000113743237619198628596125417828123203135129169924664746063254613521624176939063994065832174853147887967718148877989887493129111265 : Int) = (-172783115421955596594863107913740699273237993859316264063304328294634973558100057341963792930427468984601127314206288891863516569623796968 : Int) * 1 * 1633805000113743237619198628596125417828123203135129169924664746063254613521624176939063994065832174853147887967718148877989887493129111265 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G036082P02LogY * q11EdgeS002G036082P02LogH0)) = N3.frac (-172783115421955596594863107913740699273237993859316264063304328294634973558100057341963792930427468984601127314206288891863516569623796968) (1633805000113743237619198628596125417828123203135129169924664746063254613521624176939063994065832174853147887967718148877989887493129111265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2088681762703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6893936782930400688981846409394819111081427785475830566747155506108526315368571725851688376049175512720899072340919409210432525027389022056856594241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14399240031734118392828688628742382160409388147533659529756416259410008828401690071479391351235047436919711274083989064185311579831250065943426577946581118393423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (110341492849 : Int) * (3257363792410205232661910609980254735928862586146149011215146993991570091054188827338211609640790792620798392686799319433732862420801 : Int) * (14399240031734118392828688628742382160409388147533659529756416259410008828401690071479391351235047436919711274083989064185311579831250065943426577946581118393423 : Int) = (359422383606822181154386590805813505975692974421948947589884562838004677168338055363234972029628096702672867815321161001995301368181114370352049 : Int) * 2088681762703 * 6893936782930400688981846409394819111081427785475830566747155506108526315368571725851688376049175512720899072340919409210432525027389022056856594241 := rfl
  have hBridge32 : ((-q11EdgeS002G036082P02LogY) * q11EdgeS002G036082P02LogP6) = N3.frac (359422383606822181154386590805813505975692974421948947589884562838004677168338055363234972029628096702672867815321161001995301368181114370352049) (14399240031734118392828688628742382160409388147533659529756416259410008828401690071479391351235047436919711274083989064185311579831250065943426577946581118393423) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2088681762703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2088681762703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4362591505848111201866209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-110341492849 : Int) * (-110341492849 : Int) * (4362591505848111201866209 : Int) = (12175245044145918136801 : Int) * 2088681762703 * 2088681762703 := rfl
  have hBridge37 : (q11EdgeS002G036082P02LogY * q11EdgeS002G036082P02LogY) = N3.frac (12175245044145918136801) (4362591505848111201866209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G036082P02LogY ^ 2) = (q11EdgeS002G036082P02LogY * q11EdgeS002G036082P02LogY) := pow_two q11EdgeS002G036082P02LogY
  have hBridge39 : (q11EdgeS002G036082P02LogY ^ 2) = N3.frac (12175245044145918136801) (4362591505848111201866209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4362591505848111201866209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4362591505848111201866209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4362591505848111201866209 - (12175245044145918136801 : Int) * 1) * (4362591505848111201866209 : Int) = (4350416260803965283729408 : Int) * 1 * 4362591505848111201866209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G036082P02LogY ^ 2)) = N3.frac (4350416260803965283729408) (4362591505848111201866209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14399240031734118392828688628742382160409388147533659529756416259410008828401690071479391351235047436919711274083989064185311579831250065943426577946581118393423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4362591505848111201866209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14359054221166975617936518088402233312841618920680953299343718759625818864666196313782415470982984463251138502766275616488912472241143749157482269192510165221376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4350416260803965283729408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (359422383606822181154386590805813505975692974421948947589884562838004677168338055363234972029628096702672867815321161001995301368181114370352049 : Int) * 4362591505848111201866209 * (14359054221166975617936518088402233312841618920680953299343718759625818864666196313782415470982984463251138502766275616488912472241143749157482269192510165221376 : Int) = (359422383606822181154386590805813505975692974421948947589884562838004677168338055363234972029628096702672867815321161001995301368181114370352049 : Int) * 14399240031734118392828688628742382160409388147533659529756416259410008828401690071479391351235047436919711274083989064185311579831250065943426577946581118393423 * (4350416260803965283729408 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G036082P02LogY) * q11EdgeS002G036082P02LogP6) / ((1 : Rat) - (q11EdgeS002G036082P02LogY ^ 2))) = N3.frac (359422383606822181154386590805813505975692974421948947589884562838004677168338055363234972029628096702672867815321161001995301368181114370352049) (14359054221166975617936518088402233312841618920680953299343718759625818864666196313782415470982984463251138502766275616488912472241143749157482269192510165221376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14359054221166975617936518088402233312841618920680953299343718759625818864666196313782415470982984463251138502766275616488912472241143749157482269192510165221376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7179527110583487808968259044201116656420809460340476649671859379812909432333098156891207735491492231625569251383137808244456236120571874578741134596255082610688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (359422383606822181154386590805813505975692974421948947589884562838004677168338055363234972029628096702672867815321161001995301368181114370352049 : Int) * (7179527110583487808968259044201116656420809460340476649671859379812909432333098156891207735491492231625569251383137808244456236120571874578741134596255082610688 : Int) = (359422383606822181154386590805813505975692974421948947589884562838004677168338055363234972029628096702672867815321161001995301368181114370352049 : Int) * 1 * 14359054221166975617936518088402233312841618920680953299343718759625818864666196313782415470982984463251138502766275616488912472241143749157482269192510165221376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G036082P02LogY) * q11EdgeS002G036082P02LogP6) / ((1 : Rat) - (q11EdgeS002G036082P02LogY ^ 2)))) = N3.frac (359422383606822181154386590805813505975692974421948947589884562838004677168338055363234972029628096702672867815321161001995301368181114370352049) (7179527110583487808968259044201116656420809460340476649671859379812909432333098156891207735491492231625569251383137808244456236120571874578741134596255082610688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G036082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G036082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G036082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G036082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((61823133433 : Int) * 1099511627776 - (989170134927 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G036082P02LogUp - q11EdgeS002G036082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (989170134927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (989170134927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (989170134927 : Int) = (1 : Int) * 1099511627776 * (989170134927 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G036082P02LogUp - q11EdgeS002G036082P02LogDown) / q11EdgeS002G036082P02LogDown) = N3.frac (1) (989170134927) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1633805000113743237619198628596125417828123203135129169924664746063254613521624176939063994065832174853147887967718148877989887493129111265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7179527110583487808968259044201116656420809460340476649671859379812909432333098156891207735491492231625569251383137808244456236120571874578741134596255082610688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1184621973246275488479762742293184248309433560956178647195856797669130056334961195887049276356096218218218926478217738360335278959894359305492287208382088630763520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-172783115421955596594863107913740699273237993859316264063304328294634973558100057341963792930427468984601127314206288891863516569623796968 : Int) * 7179527110583487808968259044201116656420809460340476649671859379812909432333098156891207735491492231625569251383137808244456236120571874578741134596255082610688 - (359422383606822181154386590805813505975692974421948947589884562838004677168338055363234972029628096702672867815321161001995301368181114370352049 : Int) * 1633805000113743237619198628596125417828123203135129169924664746063254613521624176939063994065832174853147887967718148877989887493129111265) * (1184621973246275488479762742293184248309433560956178647195856797669130056334961195887049276356096218218218926478217738360335278959894359305492287208382088630763520 : Int) = (-125279745820674061777719408363258716847664273297948832939074822986651587577992258530518433014465719101438064816807451849327398232424594942030570534372007181893909 : Int) * 1633805000113743237619198628596125417828123203135129169924664746063254613521624176939063994065832174853147887967718148877989887493129111265 * 7179527110583487808968259044201116656420809460340476649671859379812909432333098156891207735491492231625569251383137808244456236120571874578741134596255082610688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G036082P02LogY * q11EdgeS002G036082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G036082P02LogY) * q11EdgeS002G036082P02LogP6) / ((1 : Rat) - (q11EdgeS002G036082P02LogY ^ 2))))) = N3.frac (-125279745820674061777719408363258716847664273297948832939074822986651587577992258530518433014465719101438064816807451849327398232424594942030570534372007181893909) (1184621973246275488479762742293184248309433560956178647195856797669130056334961195887049276356096218218218926478217738360335278959894359305492287208382088630763520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G036082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1184621973246275488479762742293184248309433560956178647195856797669130056334961195887049276356096218218218926478217738360335278959894359305492287208382088630763520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (112974355053546475265480303029364037352507930846803536147676162497437482484336967076020171771630880185911076209852002941163566490163265162038067551458557952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-125279745820674061777719408363258716847664273297948832939074822986651587577992258530518433014465719101438064816807451849327398232424594942030570534372007181893909 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1184621973246275488479762742293184248309433560956178647195856797669130056334961195887049276356096218218218926478217738360335278959894359305492287208382088630763520) * (112974355053546475265480303029364037352507930846803536147676162497437482484336967076020171771630880185911076209852002941163566490163265162038067551458557952000000000000000000000 : Int) = (144668103766379887925257330331341095769572637476916361019153064437270124775712423869508948468341458272599083001522899638990731995816745528517247977829163645626331407391967214843 : Int) * 1184621973246275488479762742293184248309433560956178647195856797669130056334961195887049276356096218218218926478217738360335278959894359305492287208382088630763520 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G036082P02LogY * q11EdgeS002G036082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G036082P02LogY) * q11EdgeS002G036082P02LogP6) / ((1 : Rat) - (q11EdgeS002G036082P02LogY ^ 2))))) + ((q11EdgeS002G036082P02LogK : Rat) * L2.lo)) = N3.frac (144668103766379887925257330331341095769572637476916361019153064437270124775712423869508948468341458272599083001522899638990731995816745528517247977829163645626331407391967214843) (112974355053546475265480303029364037352507930846803536147676162497437482484336967076020171771630880185911076209852002941163566490163265162038067551458557952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1633805000113743237619198628596125417828123203135129169924664746063254613521624176939063994065832174853147887967718148877989887493129111265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7179527110583487808968259044201116656420809460340476649671859379812909432333098156891207735491492231625569251383137808244456236120571874578741134596255082610688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1184621973246275488479762742293184248309433560956178647195856797669130056334961195887049276356096218218218926478217738360335278959894359305492287208382088630763520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-172783115421955596594863107913740699273237993859316264063304328294634973558100057341963792930427468984601127314206288891863516569623796968 : Int) * 7179527110583487808968259044201116656420809460340476649671859379812909432333098156891207735491492231625569251383137808244456236120571874578741134596255082610688 + (359422383606822181154386590805813505975692974421948947589884562838004677168338055363234972029628096702672867815321161001995301368181114370352049 : Int) * 1633805000113743237619198628596125417828123203135129169924664746063254613521624176939063994065832174853147887967718148877989887493129111265) * (1184621973246275488479762742293184248309433560956178647195856797669130056334961195887049276356096218218218926478217738360335278959894359305492287208382088630763520 : Int) = (-125279745820673943168332818111938935900089307379491860960393263743498882916086521988974967462907449233897295039535539967281019176441464283581119034604264965717739 : Int) * 1633805000113743237619198628596125417828123203135129169924664746063254613521624176939063994065832174853147887967718148877989887493129111265 * 7179527110583487808968259044201116656420809460340476649671859379812909432333098156891207735491492231625569251383137808244456236120571874578741134596255082610688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G036082P02LogY * q11EdgeS002G036082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082P02LogY) * q11EdgeS002G036082P02LogP6) / ((1 : Rat) - (q11EdgeS002G036082P02LogY ^ 2))))) = N3.frac (-125279745820673943168332818111938935900089307379491860960393263743498882916086521988974967462907449233897295039535539967281019176441464283581119034604264965717739) (1184621973246275488479762742293184248309433560956178647195856797669130056334961195887049276356096218218218926478217738360335278959894359305492287208382088630763520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1184621973246275488479762742293184248309433560956178647195856797669130056334961195887049276356096218218218926478217738360335278959894359305492287208382088630763520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (989170134927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1184621973246275488479762742293184248309433560956178647195856797669130056334961195887049276356096218218218926478217738360335278959894359305492287208382088630763520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-125279745820673943168332818111938935900089307379491860960393263743498882916086521988974967462907449233897295039535539967281019176441464283581119034604264965717739 : Int) * 989170134927 + (1 : Int) * 1184621973246275488479762742293184248309433560956178647195856797669130056334961195887049276356096218218218926478217738360335278959894359305492287208382088630763520) * (1184621973246275488479762742293184248309433560956178647195856797669130056334961195887049276356096218218218926478217738360335278959894359305492287208382088630763520 : Int) = (-125279745819476351438237064983710137604785045566263295711279809756757624357263128143659298943866391571712524946817660708576324332165986837436827372509123386719979 : Int) * 1184621973246275488479762742293184248309433560956178647195856797669130056334961195887049276356096218218218926478217738360335278959894359305492287208382088630763520 * 989170134927 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G036082P02LogY * q11EdgeS002G036082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082P02LogY) * q11EdgeS002G036082P02LogP6) / ((1 : Rat) - (q11EdgeS002G036082P02LogY ^ 2))))) + ((q11EdgeS002G036082P02LogUp - q11EdgeS002G036082P02LogDown) / q11EdgeS002G036082P02LogDown)) = N3.frac (-125279745819476351438237064983710137604785045566263295711279809756757624357263128143659298943866391571712524946817660708576324332165986837436827372509123386719979) (1184621973246275488479762742293184248309433560956178647195856797669130056334961195887049276356096218218218926478217738360335278959894359305492287208382088630763520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G036082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1184621973246275488479762742293184248309433560956178647195856797669130056334961195887049276356096218218218926478217738360335278959894359305492287208382088630763520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (112974355053546475265480303029364037352507930846803536147676162497437482484336967076020171771630880185911076209852002941163566490163265162038067551458557952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-125279745819476351438237064983710137604785045566263295711279809756757624357263128143659298943866391571712524946817660708576324332165986837436827372509123386719979 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1184621973246275488479762742293184248309433560956178647195856797669130056334961195887049276356096218218218926478217738360335278959894359305492287208382088630763520) * (112974355053546475265480303029364037352507930846803536147676162497437482484336967076020171771630880185911076209852002941163566490163265162038067551458557952000000000000000000000 : Int) = (144668103766494110484409131185646470889720223652479401344738799791865911873178019494642214362589395467566318416285585755894753426138919942323630511835537290816085376052013236997 : Int) * 1184621973246275488479762742293184248309433560956178647195856797669130056334961195887049276356096218218218926478217738360335278959894359305492287208382088630763520 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G036082P02LogY * q11EdgeS002G036082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082P02LogY) * q11EdgeS002G036082P02LogP6) / ((1 : Rat) - (q11EdgeS002G036082P02LogY ^ 2))))) + ((q11EdgeS002G036082P02LogUp - q11EdgeS002G036082P02LogDown) / q11EdgeS002G036082P02LogDown)) + ((q11EdgeS002G036082P02LogK : Rat) * L2.hi)) = N3.frac (144668103766494110484409131185646470889720223652479401344738799791865911873178019494642214362589395467566318416285585755894753426138919942323630511835537290816085376052013236997) (112974355053546475265480303029364037352507930846803536147676162497437482484336967076020171771630880185911076209852002941163566490163265162038067551458557952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (112974355053546475265480303029364037352507930846803536147676162497437482484336967076020171771630880185911076209852002941163566490163265162038067551458557952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1407967871859 : Int) * 112974355053546475265480303029364037352507930846803536147676162497437482484336967076020171771630880185911076209852002941163566490163265162038067551458557952000000000000000000000 ≤ (144668103766379887925257330331341095769572637476916361019153064437270124775712423869508948468341458272599083001522899638990731995816745528517247977829163645626331407391967214843 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54734225399250394552871181287542053320335186656074532500573579587686244163589423565462663246770643047686998587506994116616591005315986222799267736828596020774871258852038279168 rfl
  have hInt115 : (144668103766379887925257330331341095769572637476916361019153064437270124775712423869508948468341458272599083001522899638990731995816745528517247977829163645626331407391967214843 : Int) * 1099511627776 < ((1407967871859 : Int)+1) * 112974355053546475265480303029364037352507930846803536147676162497437482484336967076020171771630880185911076209852002941163566490163265162038067551458557952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58240129654296080712609121741821984032172744190729003647102582909751238320747543510557508524860237138224077622345008824546975484847278939238799814629961931225128741147961720831 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G036082P02LogY * q11EdgeS002G036082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G036082P02LogY) * q11EdgeS002G036082P02LogP6) / ((1 : Rat) - (q11EdgeS002G036082P02LogY ^ 2))))) + ((q11EdgeS002G036082P02LogK : Rat) * L2.lo))) = N3.frac (1407967871859) 1099511627776 := root129_rdn_cert (1407967871859 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (112974355053546475265480303029364037352507930846803536147676162497437482484336967076020171771630880185911076209852002941163566490163265162038067551458557952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1407967871861 : Int)-1) * 112974355053546475265480303029364037352507930846803536147676162497437482484336967076020171771630880185911076209852002941163566490163265162038067551458557952000000000000000000000 < (144668103766494110484409131185646470889720223652479401344738799791865911873178019494642214362589395467566318416285585755894753426138919942323630511835537290816085376052013236997 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67348902287440922486481294397942065218380237497571896730463851136584171626913936801016192043780248734091435520952223589374778347186989124244761566823096547138162652470336028671 rfl
  have hInt119 : (144668103766494110484409131185646470889720223652479401344738799791865911873178019494642214362589395467566318416285585755894753426138919942323630511835537290816085376052013236997 : Int) * 1099511627776 ≤ (1407967871861 : Int) * 112974355053546475265480303029364037352507930846803536147676162497437482484336967076020171771630880185911076209852002941163566490163265162038067551458557952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45625452766105552778999008631421972134127693349231639417212311360853310857423030275003979727850631451819640688899779351788788142976276037793305984635461404861837347529663971328 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G036082P02LogY * q11EdgeS002G036082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082P02LogY) * q11EdgeS002G036082P02LogP6) / ((1 : Rat) - (q11EdgeS002G036082P02LogY ^ 2))))) + ((q11EdgeS002G036082P02LogUp - q11EdgeS002G036082P02LogDown) / q11EdgeS002G036082P02LogDown)) + ((q11EdgeS002G036082P02LogK : Rat) * L2.hi))) = N3.frac (1407967871861) 1099511627776 := root129_rup_cert (1407967871861 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G036082P02LogPositive.lo = N3.frac (1407967871859) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G036082P02LogPositive.hi = N3.frac (1407967871861) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1407967871859 : Int) * 1099511627776 = (1407967871859 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G036082P02LogY * q11EdgeS002G036082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G036082P02LogY) * q11EdgeS002G036082P02LogP6) / ((1 : Rat) - (q11EdgeS002G036082P02LogY ^ 2))))) + ((q11EdgeS002G036082P02LogK : Rat) * L2.lo))) = q11EdgeS002G036082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1407967871861 : Int) * 1099511627776 = (1407967871861 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G036082P02LogY * q11EdgeS002G036082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082P02LogY) * q11EdgeS002G036082P02LogP6) / ((1 : Rat) - (q11EdgeS002G036082P02LogY ^ 2))))) + ((q11EdgeS002G036082P02LogUp - q11EdgeS002G036082P02LogDown) / q11EdgeS002G036082P02LogDown)) + ((q11EdgeS002G036082P02LogK : Rat) * L2.hi))) = q11EdgeS002G036082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G036082P02LogValue : QI := ⟨((1407967871859 : Rat) / 1099511627776), ((1407967871861 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G036082P02LogValue_exact : logI q11EdgeS002G036082P02LogArgument = q11EdgeS002G036082P02LogValue := by
  refine q11LogI082_exact q11EdgeS002G036082P02LogArgument q11EdgeS002G036082P02LogK q11EdgeS002G036082P02LogPositive q11EdgeS002G036082P02LogValue q11EdgeS002G036082P02LogK_exact q11EdgeS002G036082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P02LogArgument = N3.frac (91414567717867546937336552213985253042105801) (25402955620278014310395841134808420025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25402955620278014310395841134808420025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25402955620278014310395841134808420024999999 rfl
  have hInt7 : (0 : Int) * 25402955620278014310395841134808420025000000 < (91414567717867546937336552213985253042105801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91414567717867546937336552213985253042105800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G036082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G036082P02LogPositive.lo = N3.frac (1407967871859) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G036082P02LogPositive.hi = N3.frac (1407967871861) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G036082P02LogValue.lo = N3.frac (1407967871859) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G036082P02LogValue.hi = N3.frac (1407967871861) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1407967871859 : Int) * 1099511627776 = (1407967871859 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G036082P02LogPositive.lo = q11EdgeS002G036082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1407967871861 : Int) * 1099511627776 = (1407967871861 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G036082P02LogPositive.hi = q11EdgeS002G036082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G036082P02AtanMagnitude : Rat := ((9505904558279243808349 : Rat) / 1025839288950000000000)
def q11EdgeS002G036082P02AtanReduced : Rat := ((1025839288950000000000 : Rat) / 9505904558279243808349)
def q11EdgeS002G036082P02AtanRatio : Rat := ((1025839288950000000000 : Rat) / 9505904558279243808349)
def q11EdgeS002G036082P02AtanDown : Rat := ((59327453769 : Rat) / 549755813888)
def q11EdgeS002G036082P02AtanUp : Rat := ((118654907539 : Rat) / 1099511627776)
def q11EdgeS002G036082P02AtanIndex : Nat := 0
theorem q11EdgeS002G036082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G036082P02AtanArgument = q11EdgeS002G036082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G036082P02AtanArgument = N3.frac (9505904558279243808349) (1025839288950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1025839288950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1025839288949999999999 rfl
  have hInt5 : (0 : Int) * 1025839288950000000000 ≤ (9505904558279243808349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9505904558279243808349 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G036082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G036082P02AtanMagnitude = N3.frac (9505904558279243808349) (1025839288950000000000) := rfl
  have hInt8 : (1025839288950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1025839288950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9505904558279243808349 : Int) * 1025839288950000000000 = (9505904558279243808349 : Int) * 1025839288950000000000 := rfl
  have hBridge11 : q11EdgeS002G036082P02AtanArgument = q11EdgeS002G036082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G036082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G036082P02AtanMagnitude = q11EdgeS002G036082P02AtanReduced := by
  have hBridge1 : q11EdgeS002G036082P02AtanMagnitude = N3.frac (9505904558279243808349) (1025839288950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1025839288950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1025839288949999999999 rfl
  have hInt5 : (1 : Int) * 1025839288950000000000 < (9505904558279243808349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8480065269329243808348 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G036082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1025839288950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9505904558279243808349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9505904558279243808349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1025839288950000000000 * (9505904558279243808349 : Int) = (1025839288950000000000 : Int) * 1 * (9505904558279243808349 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G036082P02AtanMagnitude) = N3.frac (1025839288950000000000) (9505904558279243808349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G036082P02AtanReduced = N3.frac (1025839288950000000000) (9505904558279243808349) := rfl
  have hInt14 : (9505904558279243808349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9505904558279243808349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1025839288950000000000 : Int) * 9505904558279243808349 = (1025839288950000000000 : Int) * 9505904558279243808349 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G036082P02AtanMagnitude) = q11EdgeS002G036082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G036082P02AtanIndex_exact : atIdx q11EdgeS002G036082P02AtanReduced = q11EdgeS002G036082P02AtanIndex := by
  have hBridge1 : q11EdgeS002G036082P02AtanReduced = N3.frac (1025839288950000000000) (9505904558279243808349) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9505904558279243808349 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9505904558279243808348 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1025839288950000000000 : Int) * 8 < (1 : Int) * 9505904558279243808349 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1299190246679243808348 rfl
  have hBridge13 : q11EdgeS002G036082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G036082P02AtanIndex]
theorem q11EdgeS002G036082P02AtanRatio_exact : (q11EdgeS002G036082P02AtanReduced - (q11EdgeS002G036082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G036082P02AtanReduced * ((q11EdgeS002G036082P02AtanIndex : Rat) / 4)) = q11EdgeS002G036082P02AtanRatio := by
  have hBridge1 : q11EdgeS002G036082P02AtanReduced = N3.frac (1025839288950000000000) (9505904558279243808349) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G036082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G036082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G036082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G036082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9505904558279243808349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9505904558279243808349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1025839288950000000000 : Int) * 1 - (0 : Int) * 9505904558279243808349) * (9505904558279243808349 : Int) = (1025839288950000000000 : Int) * 9505904558279243808349 * 1 := rfl
  have hBridge16 : (q11EdgeS002G036082P02AtanReduced - ((q11EdgeS002G036082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1025839288950000000000) (9505904558279243808349) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9505904558279243808349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1025839288950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9505904558279243808349 * 1 := rfl
  have hBridge22 : (q11EdgeS002G036082P02AtanReduced * ((q11EdgeS002G036082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G036082P02AtanReduced * ((q11EdgeS002G036082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9505904558279243808349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9505904558279243808349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1025839288950000000000 : Int) * 1 * (9505904558279243808349 : Int) = (1025839288950000000000 : Int) * 9505904558279243808349 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G036082P02AtanReduced - ((q11EdgeS002G036082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G036082P02AtanReduced * ((q11EdgeS002G036082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1025839288950000000000) (9505904558279243808349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G036082P02AtanRatio = N3.frac (1025839288950000000000) (9505904558279243808349) := rfl
  have hInt35 : (9505904558279243808349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9505904558279243808349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1025839288950000000000 : Int) * 9505904558279243808349 = (1025839288950000000000 : Int) * 9505904558279243808349 := rfl
  have hBridge38 : ((q11EdgeS002G036082P02AtanReduced - ((q11EdgeS002G036082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G036082P02AtanReduced * ((q11EdgeS002G036082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G036082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G036082P02AtanDown_exact : rdn q11EdgeS002G036082P02AtanRatio = q11EdgeS002G036082P02AtanDown := by
  have hBridge1 : q11EdgeS002G036082P02AtanRatio = N3.frac (1025839288950000000000) (9505904558279243808349) := rfl
  have hInt2 : 0 < (9505904558279243808349 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (118654907538 : Int) * 9505904558279243808349 ≤ (1025839288950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2312503410990412565238 rfl
  have hInt4 : (1025839288950000000000 : Int) * 1099511627776 < ((118654907538 : Int)+1) * 9505904558279243808349 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7193401147288831243110 rfl
  have hBridge5 : (rdn q11EdgeS002G036082P02AtanRatio) = N3.frac (118654907538) 1099511627776 := root129_rdn_cert (118654907538 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G036082P02AtanDown = N3.frac (59327453769) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (118654907538 : Int) * 549755813888 = (59327453769 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G036082P02AtanRatio) = q11EdgeS002G036082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G036082P02AtanUp_exact : rup q11EdgeS002G036082P02AtanRatio = q11EdgeS002G036082P02AtanUp := by
  have hBridge1 : q11EdgeS002G036082P02AtanRatio = N3.frac (1025839288950000000000) (9505904558279243808349) := rfl
  have hInt2 : 0 < (9505904558279243808349 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((118654907539 : Int)-1) * 9505904558279243808349 < (1025839288950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2312503410990412565237 rfl
  have hInt4 : (1025839288950000000000 : Int) * 1099511627776 ≤ (118654907539 : Int) * 9505904558279243808349 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7193401147288831243111 rfl
  have hBridge5 : (rup q11EdgeS002G036082P02AtanRatio) = N3.frac (118654907539) 1099511627776 := root129_rup_cert (118654907539 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G036082P02AtanUp = N3.frac (118654907539) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (118654907539 : Int) * 1099511627776 = (118654907539 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G036082P02AtanRatio) = q11EdgeS002G036082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G036082P02AtanH0 : Rat := ((967122694558683473361602267835434887561619684178451400208183422245842483685820320572953433531123186554602462066584677293 : Rat) / (385 * 2 ^ 390))
def q11EdgeS002G036082P02AtanH1 : Rat := ((3190063118988387690033804973144712653179268951504125377029395413950889155819068614048043899296681 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS002G036082P02AtanH2 : Rat := ((2108213620865598070796996871635129929202749870942596063704762973468246413 : Rat) / (385 * 2 ^ 234))
def q11EdgeS002G036082P02AtanH3 : Rat := ((995767882605173789596147323477736319275012479591 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G036082P02AtanH4 : Rat := ((3292868283003814739693735 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G036082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G036082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G036082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G036082P02AtanP1 : Rat := ((3519746770712832305361 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G036082P02AtanP2 : Rat := ((12388617329943411309200196763506277949340321 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G036082P02AtanP3 : Rat := ((43604795840665352889877662100925491134917809494737870587581760881 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G036082P02AtanP4 : Rat := ((153477839347774217628954294407494008869450290681973582424709115861150086636879076383041 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G036082P02AtanP5 : Rat := ((540203129420311171232888028394971718498794076200643645956321484386944137194510959013983233827877525513782801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G036082P02AtanP6 : Rat := ((1901378220306106459449781611442791588330245417360240656212301219891632986287615766805356185888743308387657461482852660016661896161 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G036082P02AtanH6_exact : hsum (-q11EdgeS002G036082P02AtanDown ^ 2) 6 0 = q11EdgeS002G036082P02AtanH6 := by
  have hBridge1 : q11EdgeS002G036082P02AtanDown = N3.frac (59327453769) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59327453769 : Int) * (59327453769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3519746770712832305361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G036082P02AtanDown * q11EdgeS002G036082P02AtanDown) = N3.frac (3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P02AtanDown ^ 2) = (q11EdgeS002G036082P02AtanDown * q11EdgeS002G036082P02AtanDown) := pow_two q11EdgeS002G036082P02AtanDown
  have hBridge8 : (q11EdgeS002G036082P02AtanDown ^ 2) = N3.frac (3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P02AtanDown ^ 2)) = N3.frac (-3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G036082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G036082P02AtanH5_exact : hsum (-q11EdgeS002G036082P02AtanDown ^ 2) 5 1 = q11EdgeS002G036082P02AtanH5 := by
  have hBridge1 : q11EdgeS002G036082P02AtanDown = N3.frac (59327453769) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59327453769 : Int) * (59327453769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3519746770712832305361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G036082P02AtanDown * q11EdgeS002G036082P02AtanDown) = N3.frac (3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P02AtanDown ^ 2) = (q11EdgeS002G036082P02AtanDown * q11EdgeS002G036082P02AtanDown) := pow_two q11EdgeS002G036082P02AtanDown
  have hBridge8 : (q11EdgeS002G036082P02AtanDown ^ 2) = N3.frac (3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P02AtanDown ^ 2)) = N3.frac (-3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3519746770712832305361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P02AtanDown ^ 2)) * q11EdgeS002G036082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G036082P02AtanDown ^ 2)) * q11EdgeS002G036082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G036082P02AtanDown ^ 2)) * q11EdgeS002G036082P02AtanH6)) = q11EdgeS002G036082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P02AtanDown ^ 2) 5 0 q11EdgeS002G036082P02AtanH6 q11EdgeS002G036082P02AtanH5 q11EdgeS002G036082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4ee75cdf39655f13 : q11EdgeS002G036082P02AtanH4 = N3.frac (3292868283003814739693735) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G036082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P02AtanH4_exact : hsum (-q11EdgeS002G036082P02AtanDown ^ 2) 4 2 = q11EdgeS002G036082P02AtanH4 := by
  have hBridge1 : q11EdgeS002G036082P02AtanDown = N3.frac (59327453769) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59327453769 : Int) * (59327453769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3519746770712832305361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G036082P02AtanDown * q11EdgeS002G036082P02AtanDown) = N3.frac (3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P02AtanDown ^ 2) = (q11EdgeS002G036082P02AtanDown * q11EdgeS002G036082P02AtanDown) := pow_two q11EdgeS002G036082P02AtanDown
  have hBridge8 : (q11EdgeS002G036082P02AtanDown ^ 2) = N3.frac (3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P02AtanDown ^ 2)) = N3.frac (-3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P02AtanH4 = N3.frac (3292868283003814739693735) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4ee75cdf39655f13
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3519746770712832305361 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3519746770712832305361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P02AtanDown ^ 2)) * q11EdgeS002G036082P02AtanH5) = N3.frac (-3519746770712832305361) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3519746770712832305361 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3292868283003814739693735 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G036082P02AtanDown ^ 2)) * q11EdgeS002G036082P02AtanH5)) = N3.frac (3292868283003814739693735) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3292868283003814739693735 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3292868283003814739693735 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G036082P02AtanDown ^ 2)) * q11EdgeS002G036082P02AtanH5)) = q11EdgeS002G036082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P02AtanDown ^ 2) 4 1 q11EdgeS002G036082P02AtanH5 q11EdgeS002G036082P02AtanH4 q11EdgeS002G036082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_17c9565fd18058b5 : q11EdgeS002G036082P02AtanH3 = N3.frac (995767882605173789596147323477736319275012479591) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G036082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P02AtanH3_exact : hsum (-q11EdgeS002G036082P02AtanDown ^ 2) 3 3 = q11EdgeS002G036082P02AtanH3 := by
  have hBridge1 : q11EdgeS002G036082P02AtanDown = N3.frac (59327453769) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59327453769 : Int) * (59327453769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3519746770712832305361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G036082P02AtanDown * q11EdgeS002G036082P02AtanDown) = N3.frac (3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P02AtanDown ^ 2) = (q11EdgeS002G036082P02AtanDown * q11EdgeS002G036082P02AtanDown) := pow_two q11EdgeS002G036082P02AtanDown
  have hBridge8 : (q11EdgeS002G036082P02AtanDown ^ 2) = N3.frac (3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P02AtanDown ^ 2)) = N3.frac (-3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P02AtanH3 = N3.frac (995767882605173789596147323477736319275012479591) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_17c9565fd18058b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P02AtanH4 = N3.frac (3292868283003814739693735) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4ee75cdf39655f13
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3519746770712832305361 : Int) * (3292868283003814739693735 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1287784722831709524126571287815465248348734815 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P02AtanDown ^ 2)) * q11EdgeS002G036082P02AtanH4) = N3.frac (-1287784722831709524126571287815465248348734815) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1287784722831709524126571287815465248348734815 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (995767882605173789596147323477736319275012479591 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G036082P02AtanDown ^ 2)) * q11EdgeS002G036082P02AtanH4)) = N3.frac (995767882605173789596147323477736319275012479591) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (995767882605173789596147323477736319275012479591 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (995767882605173789596147323477736319275012479591 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G036082P02AtanDown ^ 2)) * q11EdgeS002G036082P02AtanH4)) = q11EdgeS002G036082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P02AtanDown ^ 2) 3 2 q11EdgeS002G036082P02AtanH4 q11EdgeS002G036082P02AtanH3 q11EdgeS002G036082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9c45a610f83882f8 : q11EdgeS002G036082P02AtanH2 = N3.frac (2108213620865598070796996871635129929202749870942596063704762973468246413) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G036082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P02AtanH2_exact : hsum (-q11EdgeS002G036082P02AtanDown ^ 2) 2 4 = q11EdgeS002G036082P02AtanH2 := by
  have hBridge1 : q11EdgeS002G036082P02AtanDown = N3.frac (59327453769) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59327453769 : Int) * (59327453769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3519746770712832305361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G036082P02AtanDown * q11EdgeS002G036082P02AtanDown) = N3.frac (3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P02AtanDown ^ 2) = (q11EdgeS002G036082P02AtanDown * q11EdgeS002G036082P02AtanDown) := pow_two q11EdgeS002G036082P02AtanDown
  have hBridge8 : (q11EdgeS002G036082P02AtanDown ^ 2) = N3.frac (3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P02AtanDown ^ 2)) = N3.frac (-3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P02AtanH2 = N3.frac (2108213620865598070796996871635129929202749870942596063704762973468246413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9c45a610f83882f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P02AtanH3 = N3.frac (995767882605173789596147323477736319275012479591) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_17c9565fd18058b5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3519746770712832305361 : Int) * (995767882605173789596147323477736319275012479591 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-3504850789179115146581586789238782030438338497176599057058897492387351 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P02AtanDown ^ 2)) * q11EdgeS002G036082P02AtanH3) = N3.frac (-3504850789179115146581586789238782030438338497176599057058897492387351) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-3504850789179115146581586789238782030438338497176599057058897492387351 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2108213620865598070796996871635129929202749870942596063704762973468246413 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G036082P02AtanDown ^ 2)) * q11EdgeS002G036082P02AtanH3)) = N3.frac (2108213620865598070796996871635129929202749870942596063704762973468246413) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2108213620865598070796996871635129929202749870942596063704762973468246413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2108213620865598070796996871635129929202749870942596063704762973468246413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G036082P02AtanDown ^ 2)) * q11EdgeS002G036082P02AtanH3)) = q11EdgeS002G036082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P02AtanDown ^ 2) 2 3 q11EdgeS002G036082P02AtanH3 q11EdgeS002G036082P02AtanH2 q11EdgeS002G036082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cdc35ee6a373bdf5 : q11EdgeS002G036082P02AtanH1 = N3.frac (3190063118988387690033804973144712653179268951504125377029395413950889155819068614048043899296681) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G036082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P02AtanH1_exact : hsum (-q11EdgeS002G036082P02AtanDown ^ 2) 1 5 = q11EdgeS002G036082P02AtanH1 := by
  have hBridge1 : q11EdgeS002G036082P02AtanDown = N3.frac (59327453769) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59327453769 : Int) * (59327453769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3519746770712832305361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G036082P02AtanDown * q11EdgeS002G036082P02AtanDown) = N3.frac (3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P02AtanDown ^ 2) = (q11EdgeS002G036082P02AtanDown * q11EdgeS002G036082P02AtanDown) := pow_two q11EdgeS002G036082P02AtanDown
  have hBridge8 : (q11EdgeS002G036082P02AtanDown ^ 2) = N3.frac (3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P02AtanDown ^ 2)) = N3.frac (-3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P02AtanH1 = N3.frac (3190063118988387690033804973144712653179268951504125377029395413950889155819068614048043899296681) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cdc35ee6a373bdf5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P02AtanH2 = N3.frac (2108213620865598070796996871635129929202749870942596063704762973468246413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9c45a610f83882f8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3519746770712832305361 : Int) * (2108213620865598070796996871635129929202749870942596063704762973468246413 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-7420378084014496189361046549780110557484882190436484257924209687665326218574279378308808920093 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P02AtanDown ^ 2)) * q11EdgeS002G036082P02AtanH2) = N3.frac (-7420378084014496189361046549780110557484882190436484257924209687665326218574279378308808920093) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-7420378084014496189361046549780110557484882190436484257924209687665326218574279378308808920093 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3190063118988387690033804973144712653179268951504125377029395413950889155819068614048043899296681 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G036082P02AtanDown ^ 2)) * q11EdgeS002G036082P02AtanH2)) = N3.frac (3190063118988387690033804973144712653179268951504125377029395413950889155819068614048043899296681) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3190063118988387690033804973144712653179268951504125377029395413950889155819068614048043899296681 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3190063118988387690033804973144712653179268951504125377029395413950889155819068614048043899296681 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G036082P02AtanDown ^ 2)) * q11EdgeS002G036082P02AtanH2)) = q11EdgeS002G036082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P02AtanDown ^ 2) 1 4 q11EdgeS002G036082P02AtanH2 q11EdgeS002G036082P02AtanH1 q11EdgeS002G036082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7c4495da10b0e93e : q11EdgeS002G036082P02AtanH0 = N3.frac (967122694558683473361602267835434887561619684178451400208183422245842483685820320572953433531123186554602462066584677293) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G036082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P02AtanH0_exact : hsum (-q11EdgeS002G036082P02AtanDown ^ 2) 0 6 = q11EdgeS002G036082P02AtanH0 := by
  have hBridge1 : q11EdgeS002G036082P02AtanDown = N3.frac (59327453769) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59327453769 : Int) * (59327453769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3519746770712832305361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G036082P02AtanDown * q11EdgeS002G036082P02AtanDown) = N3.frac (3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P02AtanDown ^ 2) = (q11EdgeS002G036082P02AtanDown * q11EdgeS002G036082P02AtanDown) := pow_two q11EdgeS002G036082P02AtanDown
  have hBridge8 : (q11EdgeS002G036082P02AtanDown ^ 2) = N3.frac (3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P02AtanDown ^ 2)) = N3.frac (-3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P02AtanH0 = N3.frac (967122694558683473361602267835434887561619684178451400208183422245842483685820320572953433531123186554602462066584677293) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7c4495da10b0e93e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P02AtanH1 = N3.frac (3190063118988387690033804973144712653179268951504125377029395413950889155819068614048043899296681) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cdc35ee6a373bdf5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3519746770712832305361 : Int) * (3190063118988387690033804973144712653179268951504125377029395413950889155819068614048043899296681 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-3742738120476494428953280232103756595545091445817205690062527234772100763870948892294086989241134834872851614575268947 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P02AtanDown ^ 2)) * q11EdgeS002G036082P02AtanH1) = N3.frac (-3742738120476494428953280232103756595545091445817205690062527234772100763870948892294086989241134834872851614575268947) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-3742738120476494428953280232103756595545091445817205690062527234772100763870948892294086989241134834872851614575268947 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (967122694558683473361602267835434887561619684178451400208183422245842483685820320572953433531123186554602462066584677293 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G036082P02AtanDown ^ 2)) * q11EdgeS002G036082P02AtanH1)) = N3.frac (967122694558683473361602267835434887561619684178451400208183422245842483685820320572953433531123186554602462066584677293) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (967122694558683473361602267835434887561619684178451400208183422245842483685820320572953433531123186554602462066584677293 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (967122694558683473361602267835434887561619684178451400208183422245842483685820320572953433531123186554602462066584677293 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G036082P02AtanDown ^ 2)) * q11EdgeS002G036082P02AtanH1)) = q11EdgeS002G036082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P02AtanDown ^ 2) 0 5 q11EdgeS002G036082P02AtanH1 q11EdgeS002G036082P02AtanH0 q11EdgeS002G036082P02AtanH1_exact hBridge33
theorem q11EdgeS002G036082P02AtanP0_exact : (q11EdgeS002G036082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G036082P02AtanP0 := by
  have hBridge1 : q11EdgeS002G036082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G036082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f331eaa31376cb49 : q11EdgeS002G036082P02AtanP1 = N3.frac (3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G036082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P02AtanP1_exact : (q11EdgeS002G036082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G036082P02AtanP1 := by
  have hBridge1 : q11EdgeS002G036082P02AtanP1 = N3.frac (3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f331eaa31376cb49
  have hBridge2 : q11EdgeS002G036082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G036082P02AtanDown = N3.frac (59327453769) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59327453769 : Int) * (59327453769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3519746770712832305361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G036082P02AtanDown * q11EdgeS002G036082P02AtanDown) = N3.frac (3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P02AtanDown ^ 2) = (q11EdgeS002G036082P02AtanDown * q11EdgeS002G036082P02AtanDown) := pow_two q11EdgeS002G036082P02AtanDown
  have hBridge10 : (q11EdgeS002G036082P02AtanDown ^ 2) = N3.frac (3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3519746770712832305361 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3519746770712832305361 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P02AtanP0 * (q11EdgeS002G036082P02AtanDown ^ 2)) = N3.frac (3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3519746770712832305361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3519746770712832305361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P02AtanP0 * (q11EdgeS002G036082P02AtanDown ^ 2)) = q11EdgeS002G036082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P02AtanDown ^ 2) 0 q11EdgeS002G036082P02AtanP0 q11EdgeS002G036082P02AtanP1 q11EdgeS002G036082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7840707f7539d7d9 : q11EdgeS002G036082P02AtanP2 = N3.frac (12388617329943411309200196763506277949340321) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G036082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P02AtanP2_exact : (q11EdgeS002G036082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G036082P02AtanP2 := by
  have hBridge1 : q11EdgeS002G036082P02AtanP2 = N3.frac (12388617329943411309200196763506277949340321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7840707f7539d7d9
  have hBridge2 : q11EdgeS002G036082P02AtanP1 = N3.frac (3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f331eaa31376cb49
  have hBridge3 : q11EdgeS002G036082P02AtanDown = N3.frac (59327453769) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59327453769 : Int) * (59327453769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3519746770712832305361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G036082P02AtanDown * q11EdgeS002G036082P02AtanDown) = N3.frac (3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P02AtanDown ^ 2) = (q11EdgeS002G036082P02AtanDown * q11EdgeS002G036082P02AtanDown) := pow_two q11EdgeS002G036082P02AtanDown
  have hBridge10 : (q11EdgeS002G036082P02AtanDown ^ 2) = N3.frac (3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3519746770712832305361 : Int) * (3519746770712832305361 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (12388617329943411309200196763506277949340321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P02AtanP1 * (q11EdgeS002G036082P02AtanDown ^ 2)) = N3.frac (12388617329943411309200196763506277949340321) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12388617329943411309200196763506277949340321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (12388617329943411309200196763506277949340321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P02AtanP1 * (q11EdgeS002G036082P02AtanDown ^ 2)) = q11EdgeS002G036082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P02AtanDown ^ 2) 1 q11EdgeS002G036082P02AtanP1 q11EdgeS002G036082P02AtanP2 q11EdgeS002G036082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bec4811e3426efce : q11EdgeS002G036082P02AtanP3 = N3.frac (43604795840665352889877662100925491134917809494737870587581760881) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G036082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P02AtanP3_exact : (q11EdgeS002G036082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G036082P02AtanP3 := by
  have hBridge1 : q11EdgeS002G036082P02AtanP3 = N3.frac (43604795840665352889877662100925491134917809494737870587581760881) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bec4811e3426efce
  have hBridge2 : q11EdgeS002G036082P02AtanP2 = N3.frac (12388617329943411309200196763506277949340321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7840707f7539d7d9
  have hBridge3 : q11EdgeS002G036082P02AtanDown = N3.frac (59327453769) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59327453769 : Int) * (59327453769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3519746770712832305361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G036082P02AtanDown * q11EdgeS002G036082P02AtanDown) = N3.frac (3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P02AtanDown ^ 2) = (q11EdgeS002G036082P02AtanDown * q11EdgeS002G036082P02AtanDown) := pow_two q11EdgeS002G036082P02AtanDown
  have hBridge10 : (q11EdgeS002G036082P02AtanDown ^ 2) = N3.frac (3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12388617329943411309200196763506277949340321 : Int) * (3519746770712832305361 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (43604795840665352889877662100925491134917809494737870587581760881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P02AtanP2 * (q11EdgeS002G036082P02AtanDown ^ 2)) = N3.frac (43604795840665352889877662100925491134917809494737870587581760881) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43604795840665352889877662100925491134917809494737870587581760881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (43604795840665352889877662100925491134917809494737870587581760881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P02AtanP2 * (q11EdgeS002G036082P02AtanDown ^ 2)) = q11EdgeS002G036082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P02AtanDown ^ 2) 2 q11EdgeS002G036082P02AtanP2 q11EdgeS002G036082P02AtanP3 q11EdgeS002G036082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_94b071626854b8aa : q11EdgeS002G036082P02AtanP4 = N3.frac (153477839347774217628954294407494008869450290681973582424709115861150086636879076383041) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G036082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P02AtanP4_exact : (q11EdgeS002G036082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G036082P02AtanP4 := by
  have hBridge1 : q11EdgeS002G036082P02AtanP4 = N3.frac (153477839347774217628954294407494008869450290681973582424709115861150086636879076383041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_94b071626854b8aa
  have hBridge2 : q11EdgeS002G036082P02AtanP3 = N3.frac (43604795840665352889877662100925491134917809494737870587581760881) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bec4811e3426efce
  have hBridge3 : q11EdgeS002G036082P02AtanDown = N3.frac (59327453769) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59327453769 : Int) * (59327453769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3519746770712832305361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G036082P02AtanDown * q11EdgeS002G036082P02AtanDown) = N3.frac (3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P02AtanDown ^ 2) = (q11EdgeS002G036082P02AtanDown * q11EdgeS002G036082P02AtanDown) := pow_two q11EdgeS002G036082P02AtanDown
  have hBridge10 : (q11EdgeS002G036082P02AtanDown ^ 2) = N3.frac (3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43604795840665352889877662100925491134917809494737870587581760881 : Int) * (3519746770712832305361 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (153477839347774217628954294407494008869450290681973582424709115861150086636879076383041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P02AtanP3 * (q11EdgeS002G036082P02AtanDown ^ 2)) = N3.frac (153477839347774217628954294407494008869450290681973582424709115861150086636879076383041) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (153477839347774217628954294407494008869450290681973582424709115861150086636879076383041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (153477839347774217628954294407494008869450290681973582424709115861150086636879076383041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P02AtanP3 * (q11EdgeS002G036082P02AtanDown ^ 2)) = q11EdgeS002G036082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P02AtanDown ^ 2) 3 q11EdgeS002G036082P02AtanP3 q11EdgeS002G036082P02AtanP4 q11EdgeS002G036082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f7c0ee9c1dd62866 : q11EdgeS002G036082P02AtanP5 = N3.frac (540203129420311171232888028394971718498794076200643645956321484386944137194510959013983233827877525513782801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G036082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P02AtanP5_exact : (q11EdgeS002G036082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G036082P02AtanP5 := by
  have hBridge1 : q11EdgeS002G036082P02AtanP5 = N3.frac (540203129420311171232888028394971718498794076200643645956321484386944137194510959013983233827877525513782801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f7c0ee9c1dd62866
  have hBridge2 : q11EdgeS002G036082P02AtanP4 = N3.frac (153477839347774217628954294407494008869450290681973582424709115861150086636879076383041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_94b071626854b8aa
  have hBridge3 : q11EdgeS002G036082P02AtanDown = N3.frac (59327453769) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59327453769 : Int) * (59327453769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3519746770712832305361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G036082P02AtanDown * q11EdgeS002G036082P02AtanDown) = N3.frac (3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P02AtanDown ^ 2) = (q11EdgeS002G036082P02AtanDown * q11EdgeS002G036082P02AtanDown) := pow_two q11EdgeS002G036082P02AtanDown
  have hBridge10 : (q11EdgeS002G036082P02AtanDown ^ 2) = N3.frac (3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (153477839347774217628954294407494008869450290681973582424709115861150086636879076383041 : Int) * (3519746770712832305361 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (540203129420311171232888028394971718498794076200643645956321484386944137194510959013983233827877525513782801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P02AtanP4 * (q11EdgeS002G036082P02AtanDown ^ 2)) = N3.frac (540203129420311171232888028394971718498794076200643645956321484386944137194510959013983233827877525513782801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (540203129420311171232888028394971718498794076200643645956321484386944137194510959013983233827877525513782801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (540203129420311171232888028394971718498794076200643645956321484386944137194510959013983233827877525513782801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P02AtanP4 * (q11EdgeS002G036082P02AtanDown ^ 2)) = q11EdgeS002G036082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P02AtanDown ^ 2) 4 q11EdgeS002G036082P02AtanP4 q11EdgeS002G036082P02AtanP5 q11EdgeS002G036082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3c15d98e832e5719 : q11EdgeS002G036082P02AtanP6 = N3.frac (1901378220306106459449781611442791588330245417360240656212301219891632986287615766805356185888743308387657461482852660016661896161) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G036082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P02AtanP6_exact : (q11EdgeS002G036082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G036082P02AtanP6 := by
  have hBridge1 : q11EdgeS002G036082P02AtanP6 = N3.frac (1901378220306106459449781611442791588330245417360240656212301219891632986287615766805356185888743308387657461482852660016661896161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3c15d98e832e5719
  have hBridge2 : q11EdgeS002G036082P02AtanP5 = N3.frac (540203129420311171232888028394971718498794076200643645956321484386944137194510959013983233827877525513782801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f7c0ee9c1dd62866
  have hBridge3 : q11EdgeS002G036082P02AtanDown = N3.frac (59327453769) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59327453769 : Int) * (59327453769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3519746770712832305361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G036082P02AtanDown * q11EdgeS002G036082P02AtanDown) = N3.frac (3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P02AtanDown ^ 2) = (q11EdgeS002G036082P02AtanDown * q11EdgeS002G036082P02AtanDown) := pow_two q11EdgeS002G036082P02AtanDown
  have hBridge10 : (q11EdgeS002G036082P02AtanDown ^ 2) = N3.frac (3519746770712832305361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (540203129420311171232888028394971718498794076200643645956321484386944137194510959013983233827877525513782801 : Int) * (3519746770712832305361 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1901378220306106459449781611442791588330245417360240656212301219891632986287615766805356185888743308387657461482852660016661896161 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P02AtanP5 * (q11EdgeS002G036082P02AtanDown ^ 2)) = N3.frac (1901378220306106459449781611442791588330245417360240656212301219891632986287615766805356185888743308387657461482852660016661896161) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1901378220306106459449781611442791588330245417360240656212301219891632986287615766805356185888743308387657461482852660016661896161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1901378220306106459449781611442791588330245417360240656212301219891632986287615766805356185888743308387657461482852660016661896161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P02AtanP5 * (q11EdgeS002G036082P02AtanDown ^ 2)) = q11EdgeS002G036082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P02AtanDown ^ 2) 5 q11EdgeS002G036082P02AtanP5 q11EdgeS002G036082P02AtanP6 q11EdgeS002G036082P02AtanP5_exact hBridge19
def q11EdgeS002G036082P02AtanSeries : QI := ⟨((225434457431445259014373397700794516678401532082170007998434287215961584657250064796607668220059607247870709683951839021968729443320796888922798029057750359 : Rat) / (5005 * 2 ^ 507)), ((225434457433439387508812488305244375078386526894608176447078215551375453767577511779666684388249574521655498426997273112554674899529864351191137565168437929 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G036082P02AtanShifted : QI := ⟨((225434457431445259014373397700794516678401532082170007998434287215961584657250064796607668220059607247870709683951839021968729443320796888922798029057750359 : Rat) / (5005 * 2 ^ 507)), ((225434457433439387508812488305244375078386526894608176447078215551375453767577511779666684388249574521655498426997273112554674899529864351191137565168437929 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G036082P02AtanPositive : QI := ⟨((58529424234026763879534588811494002128525194082856480081500281096942839884118441495518187318508592476755877285924013991529891377963359203254641617766721910143239121452219 : Rat) / (95462799072265625 * 2 ^ 507)), ((58529424234064798862309788995355978371315630714046137942313884996656337317666421344252939056958326607767589922924742031972771353908001611277046560322692438956189674193733 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS002G036082P02AtanValue : QI := ⟨((12569619841 : Rat) / 8589934592), ((804455669825 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_b5434a3be8477247 : q11EdgeS002G036082P02AtanSeries.lo = N3.frac (225434457431445259014373397700794516678401532082170007998434287215961584657250064796607668220059607247870709683951839021968729443320796888922798029057750359) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G036082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5c92c1bc185eb61b : q11EdgeS002G036082P02AtanSeries.hi = N3.frac (225434457433439387508812488305244375078386526894608176447078215551375453767577511779666684388249574521655498426997273112554674899529864351191137565168437929) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G036082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P02AtanSeries_exact : atser q11EdgeS002G036082P02AtanRatio = q11EdgeS002G036082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G036082P02AtanRatio q11EdgeS002G036082P02AtanDown q11EdgeS002G036082P02AtanUp q11EdgeS002G036082P02AtanH0 q11EdgeS002G036082P02AtanP6 q11EdgeS002G036082P02AtanSeries
    q11EdgeS002G036082P02AtanDown_exact q11EdgeS002G036082P02AtanUp_exact q11EdgeS002G036082P02AtanH0_exact q11EdgeS002G036082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P02AtanDown = N3.frac (59327453769) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G036082P02AtanUp = N3.frac (118654907539) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G036082P02AtanH0 = N3.frac (967122694558683473361602267835434887561619684178451400208183422245842483685820320572953433531123186554602462066584677293) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7c4495da10b0e93e
  have hBridge7 : q11EdgeS002G036082P02AtanP6 = N3.frac (1901378220306106459449781611442791588330245417360240656212301219891632986287615766805356185888743308387657461482852660016661896161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3c15d98e832e5719
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (59327453769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59327453769 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G036082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (59327453769 : Int) * (967122694558683473361602267835434887561619684178451400208183422245842483685820320572953433531123186554602462066584677293 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (57376926950381001623364801564772318991821704951857456191864318958762426103326641789632654419607525272962139962428878641824241567317 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G036082P02AtanDown * q11EdgeS002G036082P02AtanH0) = N3.frac (57376926950381001623364801564772318991821704951857456191864318958762426103326641789632654419607525272962139962428878641824241567317) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (59327453769 : Int) * (1901378220306106459449781611442791588330245417360240656212301219891632986287615766805356185888743308387657461482852660016661896161 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (112803928462594028001399191730018539344964714902863787550149523272223159183893935342380253939892588805876857976331839373377183414195606080809 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G036082P02AtanDown * q11EdgeS002G036082P02AtanP6) = N3.frac (112803928462594028001399191730018539344964714902863787550149523272223159183893935342380253939892588805876857976331839373377183414195606080809) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (112803928462594028001399191730018539344964714902863787550149523272223159183893935342380253939892588805876857976331839373377183414195606080809 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (112803928462594028001399191730018539344964714902863787550149523272223159183893935342380253939892588805876857976331839373377183414195606080809 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G036082P02AtanDown * q11EdgeS002G036082P02AtanP6) / (13 : Rat)) = N3.frac (112803928462594028001399191730018539344964714902863787550149523272223159183893935342380253939892588805876857976331839373377183414195606080809) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((57376926950381001623364801564772318991821704951857456191864318958762426103326641789632654419607525272962139962428878641824241567317 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (112803928462594028001399191730018539344964714902863787550149523272223159183893935342380253939892588805876857976331839373377183414195606080809 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (225434457431445259014373397700794516678401532082170007998434287215961584657250064796607668220059607247870709683951839021968729443320796888922798029057750359 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G036082P02AtanDown * q11EdgeS002G036082P02AtanH0) - ((q11EdgeS002G036082P02AtanDown * q11EdgeS002G036082P02AtanP6) / (13 : Rat))) = N3.frac (225434457431445259014373397700794516678401532082170007998434287215961584657250064796607668220059607247870709683951839021968729443320796888922798029057750359) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((57376926950381001623364801564772318991821704951857456191864318958762426103326641789632654419607525272962139962428878641824241567317 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (112803928462594028001399191730018539344964714902863787550149523272223159183893935342380253939892588805876857976331839373377183414195606080809 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (225434457431532118039289595102355594056033646357465630828909492332375199790169676629179266550273240043404426977332364202610504959638297320151728645739973289 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G036082P02AtanDown * q11EdgeS002G036082P02AtanH0) + ((q11EdgeS002G036082P02AtanDown * q11EdgeS002G036082P02AtanP6) / (13 : Rat))) = N3.frac (225434457431532118039289595102355594056033646357465630828909492332375199790169676629179266550273240043404426977332364202610504959638297320151728645739973289) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((118654907539 : Int) * 549755813888 - (59327453769 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G036082P02AtanUp - q11EdgeS002G036082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((225434457431532118039289595102355594056033646357465630828909492332375199790169676629179266550273240043404426977332364202610504959638297320151728645739973289 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (225434457433439387508812488305244375078386526894608176447078215551375453767577511779666684388249574521655498426997273112554674899529864351191137565168437929 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G036082P02AtanDown * q11EdgeS002G036082P02AtanH0) + ((q11EdgeS002G036082P02AtanDown * q11EdgeS002G036082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G036082P02AtanUp - q11EdgeS002G036082P02AtanDown)) = N3.frac (225434457433439387508812488305244375078386526894608176447078215551375453767577511779666684388249574521655498426997273112554674899529864351191137565168437929) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G036082P02AtanSeries.lo = N3.frac (225434457431445259014373397700794516678401532082170007998434287215961584657250064796607668220059607247870709683951839021968729443320796888922798029057750359) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b5434a3be8477247
  have hBridge52 : q11EdgeS002G036082P02AtanSeries.hi = N3.frac (225434457433439387508812488305244375078386526894608176447078215551375453767577511779666684388249574521655498426997273112554674899529864351191137565168437929) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5c92c1bc185eb61b
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (225434457431445259014373397700794516678401532082170007998434287215961584657250064796607668220059607247870709683951839021968729443320796888922798029057750359 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (225434457431445259014373397700794516678401532082170007998434287215961584657250064796607668220059607247870709683951839021968729443320796888922798029057750359 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G036082P02AtanDown * q11EdgeS002G036082P02AtanH0) - ((q11EdgeS002G036082P02AtanDown * q11EdgeS002G036082P02AtanP6) / (13 : Rat))) = q11EdgeS002G036082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (225434457433439387508812488305244375078386526894608176447078215551375453767577511779666684388249574521655498426997273112554674899529864351191137565168437929 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (225434457433439387508812488305244375078386526894608176447078215551375453767577511779666684388249574521655498426997273112554674899529864351191137565168437929 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G036082P02AtanDown * q11EdgeS002G036082P02AtanH0) + ((q11EdgeS002G036082P02AtanDown * q11EdgeS002G036082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G036082P02AtanUp - q11EdgeS002G036082P02AtanDown)) = q11EdgeS002G036082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_293c6ac4ba4bb1fb : q11EdgeS002G036082P02AtanShifted.lo = N3.frac (225434457431445259014373397700794516678401532082170007998434287215961584657250064796607668220059607247870709683951839021968729443320796888922798029057750359) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G036082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_235d0bb1f29d2288 : q11EdgeS002G036082P02AtanShifted.hi = N3.frac (225434457433439387508812488305244375078386526894608176447078215551375453767577511779666684388249574521655498426997273112554674899529864351191137565168437929) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G036082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P02AtanShifted_exact : atanS q11EdgeS002G036082P02AtanReduced = q11EdgeS002G036082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G036082P02AtanReduced q11EdgeS002G036082P02AtanRatio q11EdgeS002G036082P02AtanIndex q11EdgeS002G036082P02AtanSeries q11EdgeS002G036082P02AtanShifted
    q11EdgeS002G036082P02AtanIndex_exact q11EdgeS002G036082P02AtanRatio_exact q11EdgeS002G036082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P02AtanSeries.lo = N3.frac (225434457431445259014373397700794516678401532082170007998434287215961584657250064796607668220059607247870709683951839021968729443320796888922798029057750359) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b5434a3be8477247
  have hBridge5 : q11EdgeS002G036082P02AtanSeries.hi = N3.frac (225434457433439387508812488305244375078386526894608176447078215551375453767577511779666684388249574521655498426997273112554674899529864351191137565168437929) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5c92c1bc185eb61b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (225434457431445259014373397700794516678401532082170007998434287215961584657250064796607668220059607247870709683951839021968729443320796888922798029057750359 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (225434457431445259014373397700794516678401532082170007998434287215961584657250064796607668220059607247870709683951839021968729443320796888922798029057750359 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G036082P02AtanSeries.lo) = N3.frac (225434457431445259014373397700794516678401532082170007998434287215961584657250064796607668220059607247870709683951839021968729443320796888922798029057750359) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (225434457433439387508812488305244375078386526894608176447078215551375453767577511779666684388249574521655498426997273112554674899529864351191137565168437929 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (225434457433439387508812488305244375078386526894608176447078215551375453767577511779666684388249574521655498426997273112554674899529864351191137565168437929 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G036082P02AtanSeries.hi) = N3.frac (225434457433439387508812488305244375078386526894608176447078215551375453767577511779666684388249574521655498426997273112554674899529864351191137565168437929) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G036082P02AtanShifted.lo = N3.frac (225434457431445259014373397700794516678401532082170007998434287215961584657250064796607668220059607247870709683951839021968729443320796888922798029057750359) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_293c6ac4ba4bb1fb
  have hBridge17 : q11EdgeS002G036082P02AtanShifted.hi = N3.frac (225434457433439387508812488305244375078386526894608176447078215551375453767577511779666684388249574521655498426997273112554674899529864351191137565168437929) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_235d0bb1f29d2288
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (225434457431445259014373397700794516678401532082170007998434287215961584657250064796607668220059607247870709683951839021968729443320796888922798029057750359 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (225434457431445259014373397700794516678401532082170007998434287215961584657250064796607668220059607247870709683951839021968729443320796888922798029057750359 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G036082P02AtanSeries.lo) = q11EdgeS002G036082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (225434457433439387508812488305244375078386526894608176447078215551375453767577511779666684388249574521655498426997273112554674899529864351191137565168437929 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (225434457433439387508812488305244375078386526894608176447078215551375453767577511779666684388249574521655498426997273112554674899529864351191137565168437929 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G036082P02AtanSeries.hi) = q11EdgeS002G036082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G036082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_bed2e080d2d72b25 : q11EdgeS002G036082P02AtanPositive.lo = N3.frac (58529424234026763879534588811494002128525194082856480081500281096942839884118441495518187318508592476755877285924013991529891377963359203254641617766721910143239121452219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G036082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dd432106b11f5e20 : q11EdgeS002G036082P02AtanPositive.hi = N3.frac (58529424234064798862309788995355978371315630714046137942313884996656337317666421344252939056958326607767589922924742031972771353908001611277046560322692438956189674193733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G036082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P02AtanPositive_exact : atanP q11EdgeS002G036082P02AtanMagnitude = q11EdgeS002G036082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G036082P02AtanMagnitude q11EdgeS002G036082P02AtanReduced q11EdgeS002G036082P02AtanShifted q11EdgeS002G036082P02AtanPositive
    q11EdgeS002G036082P02AtanReduced_exact q11EdgeS002G036082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P02AtanMagnitude = N3.frac (9505904558279243808349) (1025839288950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1025839288950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1025839288949999999999 rfl
  have hInt7 : (1 : Int) * 1025839288950000000000 < (9505904558279243808349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8480065269329243808348 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G036082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G036082P02AtanShifted.lo = N3.frac (225434457431445259014373397700794516678401532082170007998434287215961584657250064796607668220059607247870709683951839021968729443320796888922798029057750359) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_293c6ac4ba4bb1fb
  have hBridge24 : q11EdgeS002G036082P02AtanShifted.hi = N3.frac (225434457433439387508812488305244375078386526894608176447078215551375453767577511779666684388249574521655498426997273112554674899529864351191137565168437929) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_235d0bb1f29d2288
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (225434457433439387508812488305244375078386526894608176447078215551375453767577511779666684388249574521655498426997273112554674899529864351191137565168437929 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (58529424234026763879534588811494002128525194082856480081500281096942839884118441495518187318508592476755877285924013991529891377963359203254641617766721910143239121452219 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G036082P02AtanShifted.hi) = N3.frac (58529424234026763879534588811494002128525194082856480081500281096942839884118441495518187318508592476755877285924013991529891377963359203254641617766721910143239121452219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (225434457431445259014373397700794516678401532082170007998434287215961584657250064796607668220059607247870709683951839021968729443320796888922798029057750359 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (58529424234064798862309788995355978371315630714046137942313884996656337317666421344252939056958326607767589922924742031972771353908001611277046560322692438956189674193733 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G036082P02AtanShifted.lo) = N3.frac (58529424234064798862309788995355978371315630714046137942313884996656337317666421344252939056958326607767589922924742031972771353908001611277046560322692438956189674193733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G036082P02AtanPositive.lo = N3.frac (58529424234026763879534588811494002128525194082856480081500281096942839884118441495518187318508592476755877285924013991529891377963359203254641617766721910143239121452219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bed2e080d2d72b25
  have hBridge46 : q11EdgeS002G036082P02AtanPositive.hi = N3.frac (58529424234064798862309788995355978371315630714046137942313884996656337317666421344252939056958326607767589922924742031972771353908001611277046560322692438956189674193733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dd432106b11f5e20
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (58529424234026763879534588811494002128525194082856480081500281096942839884118441495518187318508592476755877285924013991529891377963359203254641617766721910143239121452219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (58529424234026763879534588811494002128525194082856480081500281096942839884118441495518187318508592476755877285924013991529891377963359203254641617766721910143239121452219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G036082P02AtanShifted.hi) = q11EdgeS002G036082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (58529424234064798862309788995355978371315630714046137942313884996656337317666421344252939056958326607767589922924742031972771353908001611277046560322692438956189674193733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (58529424234064798862309788995355978371315630714046137942313884996656337317666421344252939056958326607767589922924742031972771353908001611277046560322692438956189674193733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G036082P02AtanShifted.lo) = q11EdgeS002G036082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G036082P02AtanValue_exact : atanI q11EdgeS002G036082P02AtanArgument = q11EdgeS002G036082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G036082P02AtanArgument q11EdgeS002G036082P02AtanMagnitude q11EdgeS002G036082P02AtanPositive q11EdgeS002G036082P02AtanValue
    q11EdgeS002G036082P02AtanMagnitude_exact q11EdgeS002G036082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P02AtanArgument = N3.frac (9505904558279243808349) (1025839288950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1025839288950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1025839288949999999999 rfl
  have hInt7 : (0 : Int) * 1025839288950000000000 ≤ (9505904558279243808349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9505904558279243808349 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G036082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G036082P02AtanPositive.lo = N3.frac (58529424234026763879534588811494002128525194082856480081500281096942839884118441495518187318508592476755877285924013991529891377963359203254641617766721910143239121452219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bed2e080d2d72b25
  have hBridge10 : q11EdgeS002G036082P02AtanPositive.hi = N3.frac (58529424234064798862309788995355978371315630714046137942313884996656337317666421344252939056958326607767589922924742031972771353908001611277046560322692438956189674193733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dd432106b11f5e20
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1608911339648 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (58529424234026763879534588811494002128525194082856480081500281096942839884118441495518187318508592476755877285924013991529891377963359203254641617766721910143239121452219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23781444109644053223879334487451040564601109800087422908055112525311253956795030540875088760239167721168654949356589481668683882631077630991148515702451749133473697234944 rfl
  have hInt13 : (58529424234026763879534588811494002128525194082856480081500281096942839884118441495518187318508592476755877285924013991529891377963359203254641617766721910143239121452219 : Int) * 1099511627776 < ((1608911339648 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 16216895715844692038366794498442840677694528482250319453673093766976709058354862396602369277092742206907975553715769296166111940152507310981286251350348250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS002G036082P02AtanPositive.lo) = N3.frac (1608911339648) 1099511627776 := root129_rdn_cert (1608911339648 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1608911339650 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (58529424234064798862309788995355978371315630714046137942313884996656337317666421344252939056958326607767589922924742031972771353908001611277046560322692438956189674193733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25603010107747784003969190324310724127423957437429348045215929431361005420438275605510611866020261023311918690721953004123385370802312156961643871260423023354471207927807 rfl
  have hInt17 : (58529424234064798862309788995355978371315630714046137942313884996656337317666421344252939056958326607767589922924742031972771353908001611277046560322692438956189674193733 : Int) * 1099511627776 ≤ (1608911339650 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14395329717740961258276938661583157114871680844908394316512276860926957594711617331966846171311648904764711812350405773711410451981272785010790895792376976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS002G036082P02AtanPositive.hi) = N3.frac (1608911339650) 1099511627776 := root129_rup_cert (1608911339650 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G036082P02AtanValue.lo = N3.frac (12569619841) (8589934592) := rfl
  have hBridge20 : q11EdgeS002G036082P02AtanValue.hi = N3.frac (804455669825) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1608911339648 : Int) * 8589934592 = (12569619841 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G036082P02AtanPositive.lo) = q11EdgeS002G036082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1608911339650 : Int) * 549755813888 = (804455669825 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G036082P02AtanPositive.hi) = q11EdgeS002G036082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G036082P02 : EV := ⟨⟨((-418513440615 : Rat) / 1099511627776), ((-418513440611 : Rat) / 1099511627776)⟩, ⟨((1407967871859 : Rat) / 2199023255552), ((1407967871861 : Rat) / 2199023255552)⟩, ⟨((12569619841 : Rat) / 8589934592), ((804455669825 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G036082P02AtU_exact : edge q11EdgeS002G036082P02U q11EdgeS002G036082Y = q11EdgeS002G036082P02 := by
  refine q11Edge082_exact q11EdgeS002G036082P02U q11EdgeS002G036082Y q11EdgeS002G036082P02LogArgument q11EdgeS002G036082P02AtanArgument q11EdgeS002G036082P02LogValue q11EdgeS002G036082P02AtanValue q11EdgeS002G036082P02
    q11EdgeS002G036082P02LogArgument_exact q11EdgeS002G036082P02AtanArgument_exact q11EdgeS002G036082P02LogValue_exact q11EdgeS002G036082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P02U = N3.frac (9505904558279243808349) (5040134484344442005000) := rfl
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
  have hInt17 : 0 < (5040134484344442005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5040134484344442004999 rfl
  have hInt18 : (0 : Int) * 5040134484344442005000 ≤ (9505904558279243808349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9505904558279243808349 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G036082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008026896868888401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008026896868888400 rfl
  have hInt22 : (0 : Int) * 1008026896868888401 ≤ (205167857790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 205167857790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G036082P02LogValue.lo = N3.frac (1407967871859) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G036082P02LogValue.hi = N3.frac (1407967871861) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1407967871859 : Int) * (2199023255552 : Int) = (1407967871859 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P02LogValue.lo) = N3.frac (1407967871859) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1407967871861 : Int) * (2199023255552 : Int) = (1407967871861 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P02LogValue.hi) = N3.frac (1407967871861) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G036082P02AtanValue.lo = N3.frac (12569619841) (8589934592) := rfl
  have hBridge37 : q11EdgeS002G036082P02AtanValue.hi = N3.frac (804455669825) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1407967871859 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-791055383693 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P02LogValue.lo) - (1 : Rat)) = N3.frac (-791055383693) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11083372942183015634351958261760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9505904558279243808349 : Int) * (-791055383693 : Int) * (11083372942183015634351958261760000 : Int) = (-7519696977698624890651412751852857 : Int) * 5040134484344442005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P02LogValue.lo) - (1 : Rat))) = N3.frac (-7519696977698624890651412751852857) (11083372942183015634351958261760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (67647539930316257533886464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (205167857790000000 : Int) * (12569619841 : Int) * (67647539930316257533886464 : Int) = (20147515437598831338984375 : Int) * 1008026896868888401 * 8589934592 := rfl
  have hBridge52 : (q11EdgeS002G036082Y * q11EdgeS002G036082P02AtanValue.lo) = N3.frac (20147515437598831338984375) (67647539930316257533886464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11083372942183015634351958261760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (67647539930316257533886464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11083372942183015634351958261760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7519696977698624890651412751852857 : Int) * 67647539930316257533886464 + (20147515437598831338984375 : Int) * 11083372942183015634351958261760000) * (11083372942183015634351958261760000 : Int) = (-4218728048402432364072212751852857 : Int) * 11083372942183015634351958261760000 * 67647539930316257533886464 := rfl
  have hBridge57 : ((q11EdgeS002G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P02AtanValue.lo)) = N3.frac (-4218728048402432364072212751852857) (11083372942183015634351958261760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1407967871861 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-791055383691 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P02LogValue.hi) - (1 : Rat)) = N3.frac (-791055383691) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11083372942183015634351958261760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9505904558279243808349 : Int) * (-791055383691 : Int) * (11083372942183015634351958261760000 : Int) = (-7519696977679613081534854264236159 : Int) * 5040134484344442005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P02LogValue.hi) - (1 : Rat))) = N3.frac (-7519696977679613081534854264236159) (11083372942183015634351958261760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4329442555540240482168733696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (205167857790000000 : Int) * (804455669825 : Int) * (4329442555540240482168733696 : Int) = (1289440988007928079583984375 : Int) * 1008026896868888401 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G036082Y * q11EdgeS002G036082P02AtanValue.hi) = N3.frac (1289440988007928079583984375) (4329442555540240482168733696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11083372942183015634351958261760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4329442555540240482168733696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11083372942183015634351958261760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7519696977679613081534854264236159 : Int) * 4329442555540240482168733696 + (1289440988007928079583984375 : Int) * 11083372942183015634351958261760000) * (11083372942183015634351958261760000 : Int) = (-4218728048379317197799854264236159 : Int) * 11083372942183015634351958261760000 * 4329442555540240482168733696 := rfl
  have hBridge77 : ((q11EdgeS002G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P02AtanValue.hi)) = N3.frac (-4218728048379317197799854264236159) (11083372942183015634351958261760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11083372942183015634351958261760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-418513440615 : Int) * 11083372942183015634351958261760000 ≤ (-4218728048402432364072212751852857 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8983217210192335192133225276243968 rfl
  have hInt80 : (-4218728048402432364072212751852857 : Int) * 1099511627776 < ((-418513440615 : Int)+1) * 11083372942183015634351958261760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2100155731990680442218732985516031 rfl
  have hBridge81 : (rdn ((q11EdgeS002G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P02AtanValue.lo))) = N3.frac (-418513440615) 1099511627776 := root129_rdn_cert (-418513440615 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11083372942183015634351958261760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-418513440611 : Int)-1) * 11083372942183015634351958261760000 < (-4218728048379317197799854264236159 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1148492478077063163122507229167615 rfl
  have hInt84 : (-4218728048379317197799854264236159 : Int) * 1099511627776 ≤ (-418513440611 : Int) * 11083372942183015634351958261760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9934880464105952471229451032592384 rfl
  have hBridge85 : (rup ((q11EdgeS002G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P02AtanValue.hi))) = N3.frac (-418513440611) 1099511627776 := root129_rup_cert (-418513440611 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G036082P02.g.lo = N3.frac (-418513440615) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-418513440615 : Int) * 1099511627776 = (-418513440615 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P02AtanValue.lo))) = q11EdgeS002G036082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G036082P02.g.hi = N3.frac (-418513440611) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-418513440611 : Int) * 1099511627776 = (-418513440611 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P02AtanValue.hi))) = q11EdgeS002G036082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G036082P02.l.lo = N3.frac (1407967871859) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1407967871859 : Int) * 2199023255552 = (1407967871859 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P02LogValue.lo) = q11EdgeS002G036082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G036082P02.l.hi = N3.frac (1407967871861) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1407967871861 : Int) * 2199023255552 = (1407967871861 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P02LogValue.hi) = q11EdgeS002G036082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G036082P02.a.lo = N3.frac (12569619841) (8589934592) := rfl
  have hInt107 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (12569619841 : Int) * 8589934592 = (12569619841 : Int) * 8589934592 := rfl
  have hBridge110 : q11EdgeS002G036082P02AtanValue.lo = q11EdgeS002G036082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G036082P02.a.hi = N3.frac (804455669825) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (804455669825 : Int) * 549755813888 = (804455669825 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G036082P02AtanValue.hi = q11EdgeS002G036082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G036082P02_exact : edge (q11EdgeS002G036082X - pinnedEdge 2) q11EdgeS002G036082Y = q11EdgeS002G036082P02 := by
  rw [q11EdgeS002G036082P02U_exact]
  exact q11EdgeS002G036082P02AtU_exact

end Li2Lean.P0.Q11Data
end
