/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G020.Coordinates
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
def q11EdgeS000G020082P03U : Rat := ((2226510402139714233831 : Rat) / 1250309078767138501250)
def q11EdgeS000G020082P03LogArgument : Rat := ((4959374620789790761890289937258983344936561 : Rat) / 1563272792447530548980880175100096251562500)
def q11EdgeS000G020082P03AtanArgument : Rat := ((742170134046571411277 : Rat) / 15003888212500000000)
theorem q11EdgeS000G020082P03U_exact : q11EdgeS000G020082X - pinnedEdge 3 = q11EdgeS000G020082P03U := by
  have hBridge1 : q11EdgeS000G020082X = N3.frac (12031814305476703188449) (5001236315068554005000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250309078767138501250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031814305476703188449 : Int) * 32 - (20 : Int) * 5001236315068554005000) * (1250309078767138501250 : Int) = (2226510402139714233831 : Int) * 5001236315068554005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G020082X - pinnedEdge 3) = N3.frac (2226510402139714233831) (1250309078767138501250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G020082P03U = N3.frac (2226510402139714233831) (1250309078767138501250) := rfl
  have hInt9 : (1250309078767138501250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250309078767138501250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2226510402139714233831 : Int) * 1250309078767138501250 = (2226510402139714233831 : Int) * 1250309078767138501250 := rfl
  have hBridge12 : (q11EdgeS000G020082X - pinnedEdge 3) = q11EdgeS000G020082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G020082P03LogArgument_exact : q11EdgeS000G020082P03U ^ 2 + q11EdgeS000G020082Y ^ 2 = q11EdgeS000G020082P03LogArgument := by
  have hBridge1 : q11EdgeS000G020082P03U = N3.frac (2226510402139714233831) (1250309078767138501250) := rfl
  have hInt2 : (1250309078767138501250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250309078767138501250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1563272792447530548980880175100096251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2226510402139714233831 : Int) * (2226510402139714233831 : Int) * (1563272792447530548980880175100096251562500 : Int) = (4957348570836351993883883687258983344936561 : Int) * 1250309078767138501250 * 1250309078767138501250 := rfl
  have hBridge6 : (q11EdgeS000G020082P03U * q11EdgeS000G020082P03U) = N3.frac (4957348570836351993883883687258983344936561) (1563272792447530548980880175100096251562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P03U ^ 2) = (q11EdgeS000G020082P03U * q11EdgeS000G020082P03U) := pow_two q11EdgeS000G020082P03U
  have hBridge8 : (q11EdgeS000G020082P03U ^ 2) = N3.frac (4957348570836351993883883687258983344936561) (1563272792447530548980880175100096251562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082Y = N3.frac (36009331710000000) (1000247263013710801) := rfl
  have hInt10 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000494587166419551347763312064061601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36009331710000000 : Int) * (36009331710000000 : Int) * (1000494587166419551347763312064061601 : Int) = (1296671970200811524100000000000000 : Int) * 1000247263013710801 * 1000247263013710801 := rfl
  have hBridge14 : (q11EdgeS000G020082Y * q11EdgeS000G020082Y) = N3.frac (1296671970200811524100000000000000) (1000494587166419551347763312064061601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G020082Y ^ 2) = (q11EdgeS000G020082Y * q11EdgeS000G020082Y) := pow_two q11EdgeS000G020082Y
  have hBridge16 : (q11EdgeS000G020082Y ^ 2) = N3.frac (1296671970200811524100000000000000) (1000494587166419551347763312064061601) := hBridge15.trans hBridge14
  have hInt17 : (1563272792447530548980880175100096251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000494587166419551347763312064061601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1563272792447530548980880175100096251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4957348570836351993883883687258983344936561 : Int) * 1000494587166419551347763312064061601 + (1296671970200811524100000000000000 : Int) * 1563272792447530548980880175100096251562500) * (1563272792447530548980880175100096251562500 : Int) = (4959374620789790761890289937258983344936561 : Int) * 1563272792447530548980880175100096251562500 * 1000494587166419551347763312064061601 := rfl
  have hBridge21 : ((q11EdgeS000G020082P03U ^ 2) + (q11EdgeS000G020082Y ^ 2)) = N3.frac (4959374620789790761890289937258983344936561) (1563272792447530548980880175100096251562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G020082P03LogArgument = N3.frac (4959374620789790761890289937258983344936561) (1563272792447530548980880175100096251562500) := rfl
  have hInt23 : (1563272792447530548980880175100096251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1563272792447530548980880175100096251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4959374620789790761890289937258983344936561 : Int) * 1563272792447530548980880175100096251562500 = (4959374620789790761890289937258983344936561 : Int) * 1563272792447530548980880175100096251562500 := rfl
  have hBridge26 : ((q11EdgeS000G020082P03U ^ 2) + (q11EdgeS000G020082Y ^ 2)) = q11EdgeS000G020082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G020082P03AtanArgument_exact : q11EdgeS000G020082P03U / q11EdgeS000G020082Y = q11EdgeS000G020082P03AtanArgument := by
  have hBridge1 : q11EdgeS000G020082P03U = N3.frac (2226510402139714233831) (1250309078767138501250) := rfl
  have hBridge2 : q11EdgeS000G020082Y = N3.frac (36009331710000000) (1000247263013710801) := rfl
  have hInt3 : (1250309078767138501250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15003888212500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (36009331710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2226510402139714233831 : Int) * 1000247263013710801 * (15003888212500000000 : Int) = (742170134046571411277 : Int) * 1250309078767138501250 * (36009331710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G020082P03U / q11EdgeS000G020082Y) = N3.frac (742170134046571411277) (15003888212500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G020082P03AtanArgument = N3.frac (742170134046571411277) (15003888212500000000) := rfl
  have hInt10 : (15003888212500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15003888212500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (742170134046571411277 : Int) * 15003888212500000000 = (742170134046571411277 : Int) * 15003888212500000000 := rfl
  have hBridge13 : (q11EdgeS000G020082P03U / q11EdgeS000G020082Y) = q11EdgeS000G020082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G020082P03LogK : Int := 2
def q11EdgeS000G020082P03LogDown : Rat := ((436015557265 : Rat) / 549755813888)
def q11EdgeS000G020082P03LogUp : Rat := ((872031114531 : Rat) / 1099511627776)
def q11EdgeS000G020082P03LogY : Rat := ((-113740256623 : Rat) / 985771371153)
theorem q11EdgeS000G020082P03LogK_exact : logRed q11EdgeS000G020082P03LogArgument = q11EdgeS000G020082P03LogK := by
  have hBridge1 : q11EdgeS000G020082P03LogArgument = N3.frac (4959374620789790761890289937258983344936561) (1563272792447530548980880175100096251562500) := rfl
  have hInt2 : (1563272792447530548980880175100096251562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-281663870294671334541969272056443061421459 : Int) * 4959374620789790761890289937258983344936561 + (893559113087234911755036403430473711961977 : Int) * 1563272792447530548980880175100096251562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G020082P03LogArgument.num = (4959374620789790761890289937258983344936561 : Int) ∧ q11EdgeS000G020082P03LogArgument.den = (1563272792447530548980880175100096251562500 : Nat) := N3.canonical hInt2 (-281663870294671334541969272056443061421459) (893559113087234911755036403430473711961977) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4959374620789790761890289937258983344936561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4959374620789790761890289937258983344936561 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4959374620789790761890289937258983344936561 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1563272792447530548980880175100096251562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1563272792447530548980880175100096251562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1563272792447530548980880175100096251562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1563272792447530548980880175100096251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3126545584895061097961760350200192503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4959374620789790761890289937258983344936561 : Int) * 1 * (3126545584895061097961760350200192503125000 : Int) = (4959374620789790761890289937258983344936561 : Int) * 1563272792447530548980880175100096251562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G020082P03LogArgument / pow2z (1 : Int)) = N3.frac (4959374620789790761890289937258983344936561) (3126545584895061097961760350200192503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3126545584895061097961760350200192503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3126545584895061097961760350200192503124999 rfl
  have hInt41 : (4 : Int) * 3126545584895061097961760350200192503125000 < (4959374620789790761890289937258983344936561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2371941522789127893823828410976180022309682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G020082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G020082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G020082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4959374620789790761890289937258983344936561 : Int) - (Nat.log2 1563272792447530548980880175100096251562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G020082P03LogArgument (1) he hBridge42
theorem q11EdgeS000G020082P03LogDown_exact : rdn (q11EdgeS000G020082P03LogArgument / pow2z q11EdgeS000G020082P03LogK) = q11EdgeS000G020082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G020082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G020082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G020082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P03LogArgument = N3.frac (4959374620789790761890289937258983344936561) (1563272792447530548980880175100096251562500) := rfl
  have hInt10 : (1563272792447530548980880175100096251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6253091169790122195923520700400385006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4959374620789790761890289937258983344936561 : Int) * 1 * (6253091169790122195923520700400385006250000 : Int) = (4959374620789790761890289937258983344936561 : Int) * 1563272792447530548980880175100096251562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P03LogArgument / pow2z q11EdgeS000G020082P03LogK) = N3.frac (4959374620789790761890289937258983344936561) (6253091169790122195923520700400385006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6253091169790122195923520700400385006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (872031114530 : Int) * 6253091169790122195923520700400385006250000 ≤ (4959374620789790761890289937258983344936561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5783846632361136632543735028782956753018336 rfl
  have hInt18 : (4959374620789790761890289937258983344936561 : Int) * 1099511627776 < ((872031114530 : Int)+1) * 6253091169790122195923520700400385006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 469244537428985563379785671617428253231663 rfl
  have hBridge19 : (rdn (q11EdgeS000G020082P03LogArgument / pow2z q11EdgeS000G020082P03LogK)) = N3.frac (872031114530) 1099511627776 := root129_rdn_cert (872031114530 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G020082P03LogDown = N3.frac (436015557265) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872031114530 : Int) * 549755813888 = (436015557265 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G020082P03LogArgument / pow2z q11EdgeS000G020082P03LogK)) = q11EdgeS000G020082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G020082P03LogUp_exact : rup (q11EdgeS000G020082P03LogArgument / pow2z q11EdgeS000G020082P03LogK) = q11EdgeS000G020082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G020082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G020082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G020082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P03LogArgument = N3.frac (4959374620789790761890289937258983344936561) (1563272792447530548980880175100096251562500) := rfl
  have hInt10 : (1563272792447530548980880175100096251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6253091169790122195923520700400385006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4959374620789790761890289937258983344936561 : Int) * 1 * (6253091169790122195923520700400385006250000 : Int) = (4959374620789790761890289937258983344936561 : Int) * 1563272792447530548980880175100096251562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P03LogArgument / pow2z q11EdgeS000G020082P03LogK) = N3.frac (4959374620789790761890289937258983344936561) (6253091169790122195923520700400385006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6253091169790122195923520700400385006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((872031114531 : Int)-1) * 6253091169790122195923520700400385006250000 < (4959374620789790761890289937258983344936561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5783846632361136632543735028782956753018335 rfl
  have hInt18 : (4959374620789790761890289937258983344936561 : Int) * 1099511627776 ≤ (872031114531 : Int) * 6253091169790122195923520700400385006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 469244537428985563379785671617428253231664 rfl
  have hBridge19 : (rup (q11EdgeS000G020082P03LogArgument / pow2z q11EdgeS000G020082P03LogK)) = N3.frac (872031114531) 1099511627776 := root129_rup_cert (872031114531 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G020082P03LogUp = N3.frac (872031114531) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872031114531 : Int) * 1099511627776 = (872031114531 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G020082P03LogArgument / pow2z q11EdgeS000G020082P03LogK)) = q11EdgeS000G020082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G020082P03LogY_exact : logCoordinate q11EdgeS000G020082P03LogDown = q11EdgeS000G020082P03LogY := by
  have hBridge1 : q11EdgeS000G020082P03LogDown = N3.frac (436015557265) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((436015557265 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-113740256623 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G020082P03LogDown - (1 : Rat)) = N3.frac (-113740256623) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((436015557265 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (985771371153 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G020082P03LogDown + (1 : Rat)) = N3.frac (985771371153) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (985771371153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (985771371153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-113740256623 : Int) * 549755813888 * (985771371153 : Int) = (-113740256623 : Int) * 549755813888 * (985771371153 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G020082P03LogDown - (1 : Rat)) / (q11EdgeS000G020082P03LogDown + (1 : Rat))) = N3.frac (-113740256623) (985771371153) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G020082P03LogDown = ((q11EdgeS000G020082P03LogDown - (1 : Rat)) / (q11EdgeS000G020082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G020082P03LogDown = N3.frac (-113740256623) (985771371153) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G020082P03LogY = N3.frac (-113740256623) (985771371153) := rfl
  have hInt23 : (985771371153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (985771371153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-113740256623 : Int) * 985771371153 = (-113740256623 : Int) * 985771371153 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G020082P03LogDown = q11EdgeS000G020082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G020082P03LogH0 : Rat := ((15956657048686069769896548776690450683900244055240181586171273049536350626039877779203830194421613991639706505950184822108 : Rat) / 15885593557167572832558697661887283894826611628188425140680059034896402780524838718829305332284986997789439848500937977565)
def q11EdgeS000G020082P03LogH1 : Rat := ((5493107952794189022926133549937700568038870692259158698061796871551992861162662190984513167915167 : Rat) / 16347488641606295339539210024112394820478597481159664581408298199558058034602119005754393218644285)
def q11EdgeS000G020082P03LogH2 : Rat := ((3396892282556403858999636749190972253964138321339181504258607602101804768 : Rat) / 16822813949364082464714266477928381504938216140744043094107639483865790365)
def q11EdgeS000G020082P03LogH3 : Rat := ((3498634044083063626694756557855655954534866589437 : Rat) / 24236743975247985976473986810665319518080983064879)
def q11EdgeS000G020082P03LogH4 : Rat := ((400208473030500575715580 : Rat) / 3563065719344507495347833)
def q11EdgeS000G020082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G020082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G020082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G020082P03LogP1 : Rat := ((12936845976665895364129 : Rat) / 971745196184865680549409)
def q11EdgeS000G020082P03LogP2 : Rat := ((167361983823976564100182033425776493499928641 : Rat) / 944288726308363089992492992623324137068090249281)
def q11EdgeS000G020082P03LogP3 : Rat := ((2165136207080033874757564681984007148993183083041702400034211118689 : Rat) / 917608033601677225348050898796093536632993607676947805133143971847224929)
def q11EdgeS000G020082P03LogP4 : Rat := ((28010033629496993105603529736561865897314703545912676338892943637709082280400672092106881 : Rat) / 891681198633070654883956910406130626571559862608708977167725356339530438251024673041148721016961)
def q11EdgeS000G020082P03LogP5 : Rat := ((362361490866034601705306202423003179892962894909801379983208799274615582266235301622946232049550695750281471649 : Rat) / 866486921300049427230474417921124576081451543355732280400730492812531060755900293754325745397362927152151264463687526049)
def q11EdgeS000G020082P03LogP6 : Rat := ((4687814795208915329054618701324738495647389022291724283745669852998587829686650136689630342550798076777453247887202707841952845078721 : Rat) / 842004503330336799867060934758860139481547642560354969711375952179050818383538845504155546684938141884261673495706545294916314472296198319055041)
theorem q11EdgeS000G020082P03LogH6_exact : hsum (q11EdgeS000G020082P03LogY ^ 2) 6 0 = q11EdgeS000G020082P03LogH6 := by
  have hBridge1 : q11EdgeS000G020082P03LogY = N3.frac (-113740256623) (985771371153) := rfl
  have hInt2 : (985771371153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985771371153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971745196184865680549409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113740256623 : Int) * (-113740256623 : Int) * (971745196184865680549409 : Int) = (12936845976665895364129 : Int) * 985771371153 * 985771371153 := rfl
  have hBridge6 : (q11EdgeS000G020082P03LogY * q11EdgeS000G020082P03LogY) = N3.frac (12936845976665895364129) (971745196184865680549409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P03LogY ^ 2) = (q11EdgeS000G020082P03LogY * q11EdgeS000G020082P03LogY) := pow_two q11EdgeS000G020082P03LogY
  have hBridge8 : (q11EdgeS000G020082P03LogY ^ 2) = N3.frac (12936845976665895364129) (971745196184865680549409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G020082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G020082P03LogH5_exact : hsum (q11EdgeS000G020082P03LogY ^ 2) 5 1 = q11EdgeS000G020082P03LogH5 := by
  have hBridge1 : q11EdgeS000G020082P03LogY = N3.frac (-113740256623) (985771371153) := rfl
  have hInt2 : (985771371153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985771371153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971745196184865680549409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113740256623 : Int) * (-113740256623 : Int) * (971745196184865680549409 : Int) = (12936845976665895364129 : Int) * 985771371153 * 985771371153 := rfl
  have hBridge6 : (q11EdgeS000G020082P03LogY * q11EdgeS000G020082P03LogY) = N3.frac (12936845976665895364129) (971745196184865680549409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P03LogY ^ 2) = (q11EdgeS000G020082P03LogY * q11EdgeS000G020082P03LogY) := pow_two q11EdgeS000G020082P03LogY
  have hBridge8 : (q11EdgeS000G020082P03LogY ^ 2) = N3.frac (12936845976665895364129) (971745196184865680549409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (971745196184865680549409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12936845976665895364129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 971745196184865680549409 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G020082P03LogY ^ 2) * q11EdgeS000G020082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G020082P03LogY ^ 2) * q11EdgeS000G020082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G020082P03LogY ^ 2) * q11EdgeS000G020082P03LogH6)) = q11EdgeS000G020082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P03LogY ^ 2) 5 0 q11EdgeS000G020082P03LogH6 q11EdgeS000G020082P03LogH5 q11EdgeS000G020082P03LogH6_exact hBridge32
theorem q11EdgeS000G020082P03LogH4_exact : hsum (q11EdgeS000G020082P03LogY ^ 2) 4 2 = q11EdgeS000G020082P03LogH4 := by
  have hBridge1 : q11EdgeS000G020082P03LogY = N3.frac (-113740256623) (985771371153) := rfl
  have hInt2 : (985771371153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985771371153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971745196184865680549409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113740256623 : Int) * (-113740256623 : Int) * (971745196184865680549409 : Int) = (12936845976665895364129 : Int) * 985771371153 * 985771371153 := rfl
  have hBridge6 : (q11EdgeS000G020082P03LogY * q11EdgeS000G020082P03LogY) = N3.frac (12936845976665895364129) (971745196184865680549409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P03LogY ^ 2) = (q11EdgeS000G020082P03LogY * q11EdgeS000G020082P03LogY) := pow_two q11EdgeS000G020082P03LogY
  have hBridge8 : (q11EdgeS000G020082P03LogY ^ 2) = N3.frac (12936845976665895364129) (971745196184865680549409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P03LogH4 = N3.frac (400208473030500575715580) (3563065719344507495347833) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (971745196184865680549409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10689197158033522486043499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12936845976665895364129 : Int) * (1 : Int) * (10689197158033522486043499 : Int) = (12936845976665895364129 : Int) * 971745196184865680549409 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G020082P03LogY ^ 2) * q11EdgeS000G020082P03LogH5) = N3.frac (12936845976665895364129) (10689197158033522486043499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10689197158033522486043499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3563065719344507495347833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10689197158033522486043499 + (12936845976665895364129 : Int) * 9) * (3563065719344507495347833 : Int) = (400208473030500575715580 : Int) * 9 * 10689197158033522486043499 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G020082P03LogY ^ 2) * q11EdgeS000G020082P03LogH5)) = N3.frac (400208473030500575715580) (3563065719344507495347833) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3563065719344507495347833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3563065719344507495347833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (400208473030500575715580 : Int) * 3563065719344507495347833 = (400208473030500575715580 : Int) * 3563065719344507495347833 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G020082P03LogY ^ 2) * q11EdgeS000G020082P03LogH5)) = q11EdgeS000G020082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P03LogY ^ 2) 4 1 q11EdgeS000G020082P03LogH5 q11EdgeS000G020082P03LogH4 q11EdgeS000G020082P03LogH5_exact hBridge32
theorem q11EdgeS000G020082P03LogH3_exact : hsum (q11EdgeS000G020082P03LogY ^ 2) 3 3 = q11EdgeS000G020082P03LogH3 := by
  have hBridge1 : q11EdgeS000G020082P03LogY = N3.frac (-113740256623) (985771371153) := rfl
  have hInt2 : (985771371153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985771371153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971745196184865680549409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113740256623 : Int) * (-113740256623 : Int) * (971745196184865680549409 : Int) = (12936845976665895364129 : Int) * 985771371153 * 985771371153 := rfl
  have hBridge6 : (q11EdgeS000G020082P03LogY * q11EdgeS000G020082P03LogY) = N3.frac (12936845976665895364129) (971745196184865680549409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P03LogY ^ 2) = (q11EdgeS000G020082P03LogY * q11EdgeS000G020082P03LogY) := pow_two q11EdgeS000G020082P03LogY
  have hBridge8 : (q11EdgeS000G020082P03LogY ^ 2) = N3.frac (12936845976665895364129) (971745196184865680549409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P03LogH3 = N3.frac (3498634044083063626694756557855655954534866589437) (24236743975247985976473986810665319518080983064879) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P03LogH4 = N3.frac (400208473030500575715580) (3563065719344507495347833) := rfl
  have hInt19 : (971745196184865680549409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3563065719344507495347833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3462391996463997996639140972952188502582997580697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12936845976665895364129 : Int) * (400208473030500575715580 : Int) * (3462391996463997996639140972952188502582997580697 : Int) = (5177435374152232865087940700495350278838429820 : Int) * 971745196184865680549409 * 3563065719344507495347833 := rfl
  have hBridge23 : ((q11EdgeS000G020082P03LogY ^ 2) * q11EdgeS000G020082P03LogH4) = N3.frac (5177435374152232865087940700495350278838429820) (3462391996463997996639140972952188502582997580697) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3462391996463997996639140972952188502582997580697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24236743975247985976473986810665319518080983064879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3462391996463997996639140972952188502582997580697 + (5177435374152232865087940700495350278838429820 : Int) * 7) * (24236743975247985976473986810665319518080983064879 : Int) = (3498634044083063626694756557855655954534866589437 : Int) * 7 * 3462391996463997996639140972952188502582997580697 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G020082P03LogY ^ 2) * q11EdgeS000G020082P03LogH4)) = N3.frac (3498634044083063626694756557855655954534866589437) (24236743975247985976473986810665319518080983064879) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24236743975247985976473986810665319518080983064879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24236743975247985976473986810665319518080983064879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3498634044083063626694756557855655954534866589437 : Int) * 24236743975247985976473986810665319518080983064879 = (3498634044083063626694756557855655954534866589437 : Int) * 24236743975247985976473986810665319518080983064879 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G020082P03LogY ^ 2) * q11EdgeS000G020082P03LogH4)) = q11EdgeS000G020082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P03LogY ^ 2) 3 2 q11EdgeS000G020082P03LogH4 q11EdgeS000G020082P03LogH3 q11EdgeS000G020082P03LogH4_exact hBridge32
theorem q11EdgeS000G020082P03LogH2_exact : hsum (q11EdgeS000G020082P03LogY ^ 2) 2 4 = q11EdgeS000G020082P03LogH2 := by
  have hBridge1 : q11EdgeS000G020082P03LogY = N3.frac (-113740256623) (985771371153) := rfl
  have hInt2 : (985771371153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985771371153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971745196184865680549409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113740256623 : Int) * (-113740256623 : Int) * (971745196184865680549409 : Int) = (12936845976665895364129 : Int) * 985771371153 * 985771371153 := rfl
  have hBridge6 : (q11EdgeS000G020082P03LogY * q11EdgeS000G020082P03LogY) = N3.frac (12936845976665895364129) (971745196184865680549409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P03LogY ^ 2) = (q11EdgeS000G020082P03LogY * q11EdgeS000G020082P03LogY) := pow_two q11EdgeS000G020082P03LogY
  have hBridge8 : (q11EdgeS000G020082P03LogY ^ 2) = N3.frac (12936845976665895364129) (971745196184865680549409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P03LogH2 = N3.frac (3396892282556403858999636749190972253964138321339181504258607602101804768) (16822813949364082464714266477928381504938216140744043094107639483865790365) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P03LogH3 = N3.frac (3498634044083063626694756557855655954534866589437) (24236743975247985976473986810665319518080983064879) := rfl
  have hInt19 : (971745196184865680549409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24236743975247985976473986810665319518080983064879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3364562789872816492942853295585676300987643228148808618821527896773158073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12936845976665895364129 : Int) * (3498634044083063626694756557855655954534866589437 : Int) * (3364562789872816492942853295585676300987643228148808618821527896773158073 : Int) = (6465898536717473211356690721059190595299018638074577087415941065729339 : Int) * 971745196184865680549409 * 24236743975247985976473986810665319518080983064879 := rfl
  have hBridge23 : ((q11EdgeS000G020082P03LogY ^ 2) * q11EdgeS000G020082P03LogH3) = N3.frac (6465898536717473211356690721059190595299018638074577087415941065729339) (3364562789872816492942853295585676300987643228148808618821527896773158073) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3364562789872816492942853295585676300987643228148808618821527896773158073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16822813949364082464714266477928381504938216140744043094107639483865790365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3364562789872816492942853295585676300987643228148808618821527896773158073 + (6465898536717473211356690721059190595299018638074577087415941065729339 : Int) * 5) * (16822813949364082464714266477928381504938216140744043094107639483865790365 : Int) = (3396892282556403858999636749190972253964138321339181504258607602101804768 : Int) * 5 * 3364562789872816492942853295585676300987643228148808618821527896773158073 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G020082P03LogY ^ 2) * q11EdgeS000G020082P03LogH3)) = N3.frac (3396892282556403858999636749190972253964138321339181504258607602101804768) (16822813949364082464714266477928381504938216140744043094107639483865790365) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16822813949364082464714266477928381504938216140744043094107639483865790365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16822813949364082464714266477928381504938216140744043094107639483865790365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3396892282556403858999636749190972253964138321339181504258607602101804768 : Int) * 16822813949364082464714266477928381504938216140744043094107639483865790365 = (3396892282556403858999636749190972253964138321339181504258607602101804768 : Int) * 16822813949364082464714266477928381504938216140744043094107639483865790365 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G020082P03LogY ^ 2) * q11EdgeS000G020082P03LogH3)) = q11EdgeS000G020082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P03LogY ^ 2) 2 3 q11EdgeS000G020082P03LogH3 q11EdgeS000G020082P03LogH2 q11EdgeS000G020082P03LogH3_exact hBridge32
theorem q11EdgeS000G020082P03LogH1_exact : hsum (q11EdgeS000G020082P03LogY ^ 2) 1 5 = q11EdgeS000G020082P03LogH1 := by
  have hBridge1 : q11EdgeS000G020082P03LogY = N3.frac (-113740256623) (985771371153) := rfl
  have hInt2 : (985771371153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985771371153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971745196184865680549409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113740256623 : Int) * (-113740256623 : Int) * (971745196184865680549409 : Int) = (12936845976665895364129 : Int) * 985771371153 * 985771371153 := rfl
  have hBridge6 : (q11EdgeS000G020082P03LogY * q11EdgeS000G020082P03LogY) = N3.frac (12936845976665895364129) (971745196184865680549409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P03LogY ^ 2) = (q11EdgeS000G020082P03LogY * q11EdgeS000G020082P03LogY) := pow_two q11EdgeS000G020082P03LogY
  have hBridge8 : (q11EdgeS000G020082P03LogY ^ 2) = N3.frac (12936845976665895364129) (971745196184865680549409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P03LogH1 = N3.frac (5493107952794189022926133549937700568038870692259158698061796871551992861162662190984513167915167) (16347488641606295339539210024112394820478597481159664581408298199558058034602119005754393218644285) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P03LogH2 = N3.frac (3396892282556403858999636749190972253964138321339181504258607602101804768) (16822813949364082464714266477928381504938216140744043094107639483865790365) := rfl
  have hInt19 : (971745196184865680549409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16822813949364082464714266477928381504938216140744043094107639483865790365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16347488641606295339539210024112394820478597481159664581408298199558058034602119005754393218644285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12936845976665895364129 : Int) * (3396892282556403858999636749190972253964138321339181504258607602101804768 : Int) * (16347488641606295339539210024112394820478597481159664581408298199558058034602119005754393218644285 : Int) = (43945072258757243079730208566902294546004865205937170925697471699306849628622522399715428367072 : Int) * 971745196184865680549409 * 16822813949364082464714266477928381504938216140744043094107639483865790365 := rfl
  have hBridge23 : ((q11EdgeS000G020082P03LogY ^ 2) * q11EdgeS000G020082P03LogH2) = N3.frac (43945072258757243079730208566902294546004865205937170925697471699306849628622522399715428367072) (16347488641606295339539210024112394820478597481159664581408298199558058034602119005754393218644285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16347488641606295339539210024112394820478597481159664581408298199558058034602119005754393218644285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16347488641606295339539210024112394820478597481159664581408298199558058034602119005754393218644285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16347488641606295339539210024112394820478597481159664581408298199558058034602119005754393218644285 + (43945072258757243079730208566902294546004865205937170925697471699306849628622522399715428367072 : Int) * 3) * (16347488641606295339539210024112394820478597481159664581408298199558058034602119005754393218644285 : Int) = (5493107952794189022926133549937700568038870692259158698061796871551992861162662190984513167915167 : Int) * 3 * 16347488641606295339539210024112394820478597481159664581408298199558058034602119005754393218644285 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G020082P03LogY ^ 2) * q11EdgeS000G020082P03LogH2)) = N3.frac (5493107952794189022926133549937700568038870692259158698061796871551992861162662190984513167915167) (16347488641606295339539210024112394820478597481159664581408298199558058034602119005754393218644285) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16347488641606295339539210024112394820478597481159664581408298199558058034602119005754393218644285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16347488641606295339539210024112394820478597481159664581408298199558058034602119005754393218644285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5493107952794189022926133549937700568038870692259158698061796871551992861162662190984513167915167 : Int) * 16347488641606295339539210024112394820478597481159664581408298199558058034602119005754393218644285 = (5493107952794189022926133549937700568038870692259158698061796871551992861162662190984513167915167 : Int) * 16347488641606295339539210024112394820478597481159664581408298199558058034602119005754393218644285 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G020082P03LogY ^ 2) * q11EdgeS000G020082P03LogH2)) = q11EdgeS000G020082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P03LogY ^ 2) 1 4 q11EdgeS000G020082P03LogH2 q11EdgeS000G020082P03LogH1 q11EdgeS000G020082P03LogH2_exact hBridge32
theorem q11EdgeS000G020082P03LogH0_exact : hsum (q11EdgeS000G020082P03LogY ^ 2) 0 6 = q11EdgeS000G020082P03LogH0 := by
  have hBridge1 : q11EdgeS000G020082P03LogY = N3.frac (-113740256623) (985771371153) := rfl
  have hInt2 : (985771371153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985771371153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971745196184865680549409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113740256623 : Int) * (-113740256623 : Int) * (971745196184865680549409 : Int) = (12936845976665895364129 : Int) * 985771371153 * 985771371153 := rfl
  have hBridge6 : (q11EdgeS000G020082P03LogY * q11EdgeS000G020082P03LogY) = N3.frac (12936845976665895364129) (971745196184865680549409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P03LogY ^ 2) = (q11EdgeS000G020082P03LogY * q11EdgeS000G020082P03LogY) := pow_two q11EdgeS000G020082P03LogY
  have hBridge8 : (q11EdgeS000G020082P03LogY ^ 2) = N3.frac (12936845976665895364129) (971745196184865680549409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P03LogH0 = N3.frac (15956657048686069769896548776690450683900244055240181586171273049536350626039877779203830194421613991639706505950184822108) (15885593557167572832558697661887283894826611628188425140680059034896402780524838718829305332284986997789439848500937977565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P03LogH1 = N3.frac (5493107952794189022926133549937700568038870692259158698061796871551992861162662190984513167915167) (16347488641606295339539210024112394820478597481159664581408298199558058034602119005754393218644285) := rfl
  have hInt19 : (971745196184865680549409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16347488641606295339539210024112394820478597481159664581408298199558058034602119005754393218644285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15885593557167572832558697661887283894826611628188425140680059034896402780524838718829305332284986997789439848500937977565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12936845976665895364129 : Int) * (5493107952794189022926133549937700568038870692259158698061796871551992861162662190984513167915167 : Int) * (15885593557167572832558697661887283894826611628188425140680059034896402780524838718829305332284986997789439848500937977565 : Int) = (71063491518496937337851114803166789073632427051756445491214014639947845515039060374524862136626993850266657449246844543 : Int) * 971745196184865680549409 * 16347488641606295339539210024112394820478597481159664581408298199558058034602119005754393218644285 := rfl
  have hBridge23 : ((q11EdgeS000G020082P03LogY ^ 2) * q11EdgeS000G020082P03LogH1) = N3.frac (71063491518496937337851114803166789073632427051756445491214014639947845515039060374524862136626993850266657449246844543) (15885593557167572832558697661887283894826611628188425140680059034896402780524838718829305332284986997789439848500937977565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15885593557167572832558697661887283894826611628188425140680059034896402780524838718829305332284986997789439848500937977565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15885593557167572832558697661887283894826611628188425140680059034896402780524838718829305332284986997789439848500937977565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15885593557167572832558697661887283894826611628188425140680059034896402780524838718829305332284986997789439848500937977565 + (71063491518496937337851114803166789073632427051756445491214014639947845515039060374524862136626993850266657449246844543 : Int) * 1) * (15885593557167572832558697661887283894826611628188425140680059034896402780524838718829305332284986997789439848500937977565 : Int) = (15956657048686069769896548776690450683900244055240181586171273049536350626039877779203830194421613991639706505950184822108 : Int) * 1 * 15885593557167572832558697661887283894826611628188425140680059034896402780524838718829305332284986997789439848500937977565 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G020082P03LogY ^ 2) * q11EdgeS000G020082P03LogH1)) = N3.frac (15956657048686069769896548776690450683900244055240181586171273049536350626039877779203830194421613991639706505950184822108) (15885593557167572832558697661887283894826611628188425140680059034896402780524838718829305332284986997789439848500937977565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15885593557167572832558697661887283894826611628188425140680059034896402780524838718829305332284986997789439848500937977565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15885593557167572832558697661887283894826611628188425140680059034896402780524838718829305332284986997789439848500937977565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15956657048686069769896548776690450683900244055240181586171273049536350626039877779203830194421613991639706505950184822108 : Int) * 15885593557167572832558697661887283894826611628188425140680059034896402780524838718829305332284986997789439848500937977565 = (15956657048686069769896548776690450683900244055240181586171273049536350626039877779203830194421613991639706505950184822108 : Int) * 15885593557167572832558697661887283894826611628188425140680059034896402780524838718829305332284986997789439848500937977565 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G020082P03LogY ^ 2) * q11EdgeS000G020082P03LogH1)) = q11EdgeS000G020082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P03LogY ^ 2) 0 5 q11EdgeS000G020082P03LogH1 q11EdgeS000G020082P03LogH0 q11EdgeS000G020082P03LogH1_exact hBridge32
theorem q11EdgeS000G020082P03LogP0_exact : (q11EdgeS000G020082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G020082P03LogP0 := by
  have hBridge1 : q11EdgeS000G020082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G020082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G020082P03LogP1_exact : (q11EdgeS000G020082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G020082P03LogP1 := by
  have hBridge1 : q11EdgeS000G020082P03LogP1 = N3.frac (12936845976665895364129) (971745196184865680549409) := rfl
  have hBridge2 : q11EdgeS000G020082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G020082P03LogY = N3.frac (-113740256623) (985771371153) := rfl
  have hInt4 : (985771371153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985771371153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971745196184865680549409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113740256623 : Int) * (-113740256623 : Int) * (971745196184865680549409 : Int) = (12936845976665895364129 : Int) * 985771371153 * 985771371153 := rfl
  have hBridge8 : (q11EdgeS000G020082P03LogY * q11EdgeS000G020082P03LogY) = N3.frac (12936845976665895364129) (971745196184865680549409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P03LogY ^ 2) = (q11EdgeS000G020082P03LogY * q11EdgeS000G020082P03LogY) := pow_two q11EdgeS000G020082P03LogY
  have hBridge10 : (q11EdgeS000G020082P03LogY ^ 2) = N3.frac (12936845976665895364129) (971745196184865680549409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971745196184865680549409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (971745196184865680549409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (12936845976665895364129 : Int) * (971745196184865680549409 : Int) = (12936845976665895364129 : Int) * 1 * 971745196184865680549409 := rfl
  have hBridge15 : (q11EdgeS000G020082P03LogP0 * (q11EdgeS000G020082P03LogY ^ 2)) = N3.frac (12936845976665895364129) (971745196184865680549409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (971745196184865680549409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (971745196184865680549409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12936845976665895364129 : Int) * 971745196184865680549409 = (12936845976665895364129 : Int) * 971745196184865680549409 := rfl
  have hBridge19 : (q11EdgeS000G020082P03LogP0 * (q11EdgeS000G020082P03LogY ^ 2)) = q11EdgeS000G020082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P03LogY ^ 2) 0 q11EdgeS000G020082P03LogP0 q11EdgeS000G020082P03LogP1 q11EdgeS000G020082P03LogP0_exact hBridge19
theorem q11EdgeS000G020082P03LogP2_exact : (q11EdgeS000G020082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G020082P03LogP2 := by
  have hBridge1 : q11EdgeS000G020082P03LogP2 = N3.frac (167361983823976564100182033425776493499928641) (944288726308363089992492992623324137068090249281) := rfl
  have hBridge2 : q11EdgeS000G020082P03LogP1 = N3.frac (12936845976665895364129) (971745196184865680549409) := rfl
  have hBridge3 : q11EdgeS000G020082P03LogY = N3.frac (-113740256623) (985771371153) := rfl
  have hInt4 : (985771371153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985771371153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971745196184865680549409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113740256623 : Int) * (-113740256623 : Int) * (971745196184865680549409 : Int) = (12936845976665895364129 : Int) * 985771371153 * 985771371153 := rfl
  have hBridge8 : (q11EdgeS000G020082P03LogY * q11EdgeS000G020082P03LogY) = N3.frac (12936845976665895364129) (971745196184865680549409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P03LogY ^ 2) = (q11EdgeS000G020082P03LogY * q11EdgeS000G020082P03LogY) := pow_two q11EdgeS000G020082P03LogY
  have hBridge10 : (q11EdgeS000G020082P03LogY ^ 2) = N3.frac (12936845976665895364129) (971745196184865680549409) := hBridge9.trans hBridge8
  have hInt11 : (971745196184865680549409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971745196184865680549409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (944288726308363089992492992623324137068090249281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12936845976665895364129 : Int) * (12936845976665895364129 : Int) * (944288726308363089992492992623324137068090249281 : Int) = (167361983823976564100182033425776493499928641 : Int) * 971745196184865680549409 * 971745196184865680549409 := rfl
  have hBridge15 : (q11EdgeS000G020082P03LogP1 * (q11EdgeS000G020082P03LogY ^ 2)) = N3.frac (167361983823976564100182033425776493499928641) (944288726308363089992492992623324137068090249281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (944288726308363089992492992623324137068090249281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (944288726308363089992492992623324137068090249281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (167361983823976564100182033425776493499928641 : Int) * 944288726308363089992492992623324137068090249281 = (167361983823976564100182033425776493499928641 : Int) * 944288726308363089992492992623324137068090249281 := rfl
  have hBridge19 : (q11EdgeS000G020082P03LogP1 * (q11EdgeS000G020082P03LogY ^ 2)) = q11EdgeS000G020082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P03LogY ^ 2) 1 q11EdgeS000G020082P03LogP1 q11EdgeS000G020082P03LogP2 q11EdgeS000G020082P03LogP1_exact hBridge19
theorem q11EdgeS000G020082P03LogP3_exact : (q11EdgeS000G020082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G020082P03LogP3 := by
  have hBridge1 : q11EdgeS000G020082P03LogP3 = N3.frac (2165136207080033874757564681984007148993183083041702400034211118689) (917608033601677225348050898796093536632993607676947805133143971847224929) := rfl
  have hBridge2 : q11EdgeS000G020082P03LogP2 = N3.frac (167361983823976564100182033425776493499928641) (944288726308363089992492992623324137068090249281) := rfl
  have hBridge3 : q11EdgeS000G020082P03LogY = N3.frac (-113740256623) (985771371153) := rfl
  have hInt4 : (985771371153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985771371153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971745196184865680549409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113740256623 : Int) * (-113740256623 : Int) * (971745196184865680549409 : Int) = (12936845976665895364129 : Int) * 985771371153 * 985771371153 := rfl
  have hBridge8 : (q11EdgeS000G020082P03LogY * q11EdgeS000G020082P03LogY) = N3.frac (12936845976665895364129) (971745196184865680549409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P03LogY ^ 2) = (q11EdgeS000G020082P03LogY * q11EdgeS000G020082P03LogY) := pow_two q11EdgeS000G020082P03LogY
  have hBridge10 : (q11EdgeS000G020082P03LogY ^ 2) = N3.frac (12936845976665895364129) (971745196184865680549409) := hBridge9.trans hBridge8
  have hInt11 : (944288726308363089992492992623324137068090249281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971745196184865680549409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (917608033601677225348050898796093536632993607676947805133143971847224929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (167361983823976564100182033425776493499928641 : Int) * (12936845976665895364129 : Int) * (917608033601677225348050898796093536632993607676947805133143971847224929 : Int) = (2165136207080033874757564681984007148993183083041702400034211118689 : Int) * 944288726308363089992492992623324137068090249281 * 971745196184865680549409 := rfl
  have hBridge15 : (q11EdgeS000G020082P03LogP2 * (q11EdgeS000G020082P03LogY ^ 2)) = N3.frac (2165136207080033874757564681984007148993183083041702400034211118689) (917608033601677225348050898796093536632993607676947805133143971847224929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (917608033601677225348050898796093536632993607676947805133143971847224929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (917608033601677225348050898796093536632993607676947805133143971847224929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2165136207080033874757564681984007148993183083041702400034211118689 : Int) * 917608033601677225348050898796093536632993607676947805133143971847224929 = (2165136207080033874757564681984007148993183083041702400034211118689 : Int) * 917608033601677225348050898796093536632993607676947805133143971847224929 := rfl
  have hBridge19 : (q11EdgeS000G020082P03LogP2 * (q11EdgeS000G020082P03LogY ^ 2)) = q11EdgeS000G020082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P03LogY ^ 2) 2 q11EdgeS000G020082P03LogP2 q11EdgeS000G020082P03LogP3 q11EdgeS000G020082P03LogP2_exact hBridge19
theorem q11EdgeS000G020082P03LogP4_exact : (q11EdgeS000G020082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G020082P03LogP4 := by
  have hBridge1 : q11EdgeS000G020082P03LogP4 = N3.frac (28010033629496993105603529736561865897314703545912676338892943637709082280400672092106881) (891681198633070654883956910406130626571559862608708977167725356339530438251024673041148721016961) := rfl
  have hBridge2 : q11EdgeS000G020082P03LogP3 = N3.frac (2165136207080033874757564681984007148993183083041702400034211118689) (917608033601677225348050898796093536632993607676947805133143971847224929) := rfl
  have hBridge3 : q11EdgeS000G020082P03LogY = N3.frac (-113740256623) (985771371153) := rfl
  have hInt4 : (985771371153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985771371153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971745196184865680549409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113740256623 : Int) * (-113740256623 : Int) * (971745196184865680549409 : Int) = (12936845976665895364129 : Int) * 985771371153 * 985771371153 := rfl
  have hBridge8 : (q11EdgeS000G020082P03LogY * q11EdgeS000G020082P03LogY) = N3.frac (12936845976665895364129) (971745196184865680549409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P03LogY ^ 2) = (q11EdgeS000G020082P03LogY * q11EdgeS000G020082P03LogY) := pow_two q11EdgeS000G020082P03LogY
  have hBridge10 : (q11EdgeS000G020082P03LogY ^ 2) = N3.frac (12936845976665895364129) (971745196184865680549409) := hBridge9.trans hBridge8
  have hInt11 : (917608033601677225348050898796093536632993607676947805133143971847224929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971745196184865680549409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (891681198633070654883956910406130626571559862608708977167725356339530438251024673041148721016961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2165136207080033874757564681984007148993183083041702400034211118689 : Int) * (12936845976665895364129 : Int) * (891681198633070654883956910406130626571559862608708977167725356339530438251024673041148721016961 : Int) = (28010033629496993105603529736561865897314703545912676338892943637709082280400672092106881 : Int) * 917608033601677225348050898796093536632993607676947805133143971847224929 * 971745196184865680549409 := rfl
  have hBridge15 : (q11EdgeS000G020082P03LogP3 * (q11EdgeS000G020082P03LogY ^ 2)) = N3.frac (28010033629496993105603529736561865897314703545912676338892943637709082280400672092106881) (891681198633070654883956910406130626571559862608708977167725356339530438251024673041148721016961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (891681198633070654883956910406130626571559862608708977167725356339530438251024673041148721016961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (891681198633070654883956910406130626571559862608708977167725356339530438251024673041148721016961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28010033629496993105603529736561865897314703545912676338892943637709082280400672092106881 : Int) * 891681198633070654883956910406130626571559862608708977167725356339530438251024673041148721016961 = (28010033629496993105603529736561865897314703545912676338892943637709082280400672092106881 : Int) * 891681198633070654883956910406130626571559862608708977167725356339530438251024673041148721016961 := rfl
  have hBridge19 : (q11EdgeS000G020082P03LogP3 * (q11EdgeS000G020082P03LogY ^ 2)) = q11EdgeS000G020082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P03LogY ^ 2) 3 q11EdgeS000G020082P03LogP3 q11EdgeS000G020082P03LogP4 q11EdgeS000G020082P03LogP3_exact hBridge19
theorem q11EdgeS000G020082P03LogP5_exact : (q11EdgeS000G020082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G020082P03LogP5 := by
  have hBridge1 : q11EdgeS000G020082P03LogP5 = N3.frac (362361490866034601705306202423003179892962894909801379983208799274615582266235301622946232049550695750281471649) (866486921300049427230474417921124576081451543355732280400730492812531060755900293754325745397362927152151264463687526049) := rfl
  have hBridge2 : q11EdgeS000G020082P03LogP4 = N3.frac (28010033629496993105603529736561865897314703545912676338892943637709082280400672092106881) (891681198633070654883956910406130626571559862608708977167725356339530438251024673041148721016961) := rfl
  have hBridge3 : q11EdgeS000G020082P03LogY = N3.frac (-113740256623) (985771371153) := rfl
  have hInt4 : (985771371153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985771371153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971745196184865680549409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113740256623 : Int) * (-113740256623 : Int) * (971745196184865680549409 : Int) = (12936845976665895364129 : Int) * 985771371153 * 985771371153 := rfl
  have hBridge8 : (q11EdgeS000G020082P03LogY * q11EdgeS000G020082P03LogY) = N3.frac (12936845976665895364129) (971745196184865680549409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P03LogY ^ 2) = (q11EdgeS000G020082P03LogY * q11EdgeS000G020082P03LogY) := pow_two q11EdgeS000G020082P03LogY
  have hBridge10 : (q11EdgeS000G020082P03LogY ^ 2) = N3.frac (12936845976665895364129) (971745196184865680549409) := hBridge9.trans hBridge8
  have hInt11 : (891681198633070654883956910406130626571559862608708977167725356339530438251024673041148721016961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971745196184865680549409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (866486921300049427230474417921124576081451543355732280400730492812531060755900293754325745397362927152151264463687526049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28010033629496993105603529736561865897314703545912676338892943637709082280400672092106881 : Int) * (12936845976665895364129 : Int) * (866486921300049427230474417921124576081451543355732280400730492812531060755900293754325745397362927152151264463687526049 : Int) = (362361490866034601705306202423003179892962894909801379983208799274615582266235301622946232049550695750281471649 : Int) * 891681198633070654883956910406130626571559862608708977167725356339530438251024673041148721016961 * 971745196184865680549409 := rfl
  have hBridge15 : (q11EdgeS000G020082P03LogP4 * (q11EdgeS000G020082P03LogY ^ 2)) = N3.frac (362361490866034601705306202423003179892962894909801379983208799274615582266235301622946232049550695750281471649) (866486921300049427230474417921124576081451543355732280400730492812531060755900293754325745397362927152151264463687526049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (866486921300049427230474417921124576081451543355732280400730492812531060755900293754325745397362927152151264463687526049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (866486921300049427230474417921124576081451543355732280400730492812531060755900293754325745397362927152151264463687526049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (362361490866034601705306202423003179892962894909801379983208799274615582266235301622946232049550695750281471649 : Int) * 866486921300049427230474417921124576081451543355732280400730492812531060755900293754325745397362927152151264463687526049 = (362361490866034601705306202423003179892962894909801379983208799274615582266235301622946232049550695750281471649 : Int) * 866486921300049427230474417921124576081451543355732280400730492812531060755900293754325745397362927152151264463687526049 := rfl
  have hBridge19 : (q11EdgeS000G020082P03LogP4 * (q11EdgeS000G020082P03LogY ^ 2)) = q11EdgeS000G020082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P03LogY ^ 2) 4 q11EdgeS000G020082P03LogP4 q11EdgeS000G020082P03LogP5 q11EdgeS000G020082P03LogP4_exact hBridge19
theorem q11EdgeS000G020082P03LogP6_exact : (q11EdgeS000G020082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G020082P03LogP6 := by
  have hBridge1 : q11EdgeS000G020082P03LogP6 = N3.frac (4687814795208915329054618701324738495647389022291724283745669852998587829686650136689630342550798076777453247887202707841952845078721) (842004503330336799867060934758860139481547642560354969711375952179050818383538845504155546684938141884261673495706545294916314472296198319055041) := rfl
  have hBridge2 : q11EdgeS000G020082P03LogP5 = N3.frac (362361490866034601705306202423003179892962894909801379983208799274615582266235301622946232049550695750281471649) (866486921300049427230474417921124576081451543355732280400730492812531060755900293754325745397362927152151264463687526049) := rfl
  have hBridge3 : q11EdgeS000G020082P03LogY = N3.frac (-113740256623) (985771371153) := rfl
  have hInt4 : (985771371153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985771371153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971745196184865680549409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113740256623 : Int) * (-113740256623 : Int) * (971745196184865680549409 : Int) = (12936845976665895364129 : Int) * 985771371153 * 985771371153 := rfl
  have hBridge8 : (q11EdgeS000G020082P03LogY * q11EdgeS000G020082P03LogY) = N3.frac (12936845976665895364129) (971745196184865680549409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P03LogY ^ 2) = (q11EdgeS000G020082P03LogY * q11EdgeS000G020082P03LogY) := pow_two q11EdgeS000G020082P03LogY
  have hBridge10 : (q11EdgeS000G020082P03LogY ^ 2) = N3.frac (12936845976665895364129) (971745196184865680549409) := hBridge9.trans hBridge8
  have hInt11 : (866486921300049427230474417921124576081451543355732280400730492812531060755900293754325745397362927152151264463687526049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971745196184865680549409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (842004503330336799867060934758860139481547642560354969711375952179050818383538845504155546684938141884261673495706545294916314472296198319055041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (362361490866034601705306202423003179892962894909801379983208799274615582266235301622946232049550695750281471649 : Int) * (12936845976665895364129 : Int) * (842004503330336799867060934758860139481547642560354969711375952179050818383538845504155546684938141884261673495706545294916314472296198319055041 : Int) = (4687814795208915329054618701324738495647389022291724283745669852998587829686650136689630342550798076777453247887202707841952845078721 : Int) * 866486921300049427230474417921124576081451543355732280400730492812531060755900293754325745397362927152151264463687526049 * 971745196184865680549409 := rfl
  have hBridge15 : (q11EdgeS000G020082P03LogP5 * (q11EdgeS000G020082P03LogY ^ 2)) = N3.frac (4687814795208915329054618701324738495647389022291724283745669852998587829686650136689630342550798076777453247887202707841952845078721) (842004503330336799867060934758860139481547642560354969711375952179050818383538845504155546684938141884261673495706545294916314472296198319055041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (842004503330336799867060934758860139481547642560354969711375952179050818383538845504155546684938141884261673495706545294916314472296198319055041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (842004503330336799867060934758860139481547642560354969711375952179050818383538845504155546684938141884261673495706545294916314472296198319055041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4687814795208915329054618701324738495647389022291724283745669852998587829686650136689630342550798076777453247887202707841952845078721 : Int) * 842004503330336799867060934758860139481547642560354969711375952179050818383538845504155546684938141884261673495706545294916314472296198319055041 = (4687814795208915329054618701324738495647389022291724283745669852998587829686650136689630342550798076777453247887202707841952845078721 : Int) * 842004503330336799867060934758860139481547642560354969711375952179050818383538845504155546684938141884261673495706545294916314472296198319055041 := rfl
  have hBridge19 : (q11EdgeS000G020082P03LogP5 * (q11EdgeS000G020082P03LogY ^ 2)) = q11EdgeS000G020082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P03LogY ^ 2) 5 q11EdgeS000G020082P03LogP5 q11EdgeS000G020082P03LogP6 q11EdgeS000G020082P03LogP5_exact hBridge19
def q11EdgeS000G020082P03LogPositive : QI := ⟨((634692032009 : Rat) / 549755813888), ((1269384064023 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G020082P03LogPositive_exact : logPos q11EdgeS000G020082P03LogArgument q11EdgeS000G020082P03LogK = q11EdgeS000G020082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G020082P03LogArgument q11EdgeS000G020082P03LogK q11EdgeS000G020082P03LogDown q11EdgeS000G020082P03LogUp q11EdgeS000G020082P03LogY q11EdgeS000G020082P03LogH0 q11EdgeS000G020082P03LogP6 q11EdgeS000G020082P03LogPositive
    q11EdgeS000G020082P03LogDown_exact q11EdgeS000G020082P03LogUp_exact q11EdgeS000G020082P03LogY_exact q11EdgeS000G020082P03LogH0_exact q11EdgeS000G020082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P03LogDown = N3.frac (436015557265) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G020082P03LogUp = N3.frac (872031114531) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G020082P03LogY = N3.frac (-113740256623) (985771371153) := rfl
  have hBridge7 : q11EdgeS000G020082P03LogH0 = N3.frac (15956657048686069769896548776690450683900244055240181586171273049536350626039877779203830194421613991639706505950184822108) (15885593557167572832558697661887283894826611628188425140680059034896402780524838718829305332284986997789439848500937977565) := rfl
  have hBridge8 : q11EdgeS000G020082P03LogP6 = N3.frac (4687814795208915329054618701324738495647389022291724283745669852998587829686650136689630342550798076777453247887202707841952845078721) (842004503330336799867060934758860139481547642560354969711375952179050818383538845504155546684938141884261673495706545294916314472296198319055041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (436015557265 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 436015557264 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G020082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (985771371153 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 985771371152 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-113740256623 : Int) * 1 < (0 : Int) * 985771371153 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113740256622 rfl
  have hBridge16 : q11EdgeS000G020082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G020082P03LogY) = N3.frac (113740256623) (985771371153) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-113740256623) (985771371153))
  have hInt18 : (985771371153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (15885593557167572832558697661887283894826611628188425140680059034896402780524838718829305332284986997789439848500937977565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15659563342428340962140379475514603034738203187912317676371878713714812844265331988834548156365065911367673099440586221750860802182445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-113740256623 : Int) * (15956657048686069769896548776690450683900244055240181586171273049536350626039877779203830194421613991639706505950184822108 : Int) * (15659563342428340962140379475514603034738203187912317676371878713714812844265331988834548156365065911367673099440586221750860802182445 : Int) = (-1814914267562755380593316018022808581420339613375348441512239784684868311372682404838198978938030358466947594543176698120843523821284 : Int) * 985771371153 * 15885593557167572832558697661887283894826611628188425140680059034896402780524838718829305332284986997789439848500937977565 := rfl
  have hBridge22 : (q11EdgeS000G020082P03LogY * q11EdgeS000G020082P03LogH0) = N3.frac (-1814914267562755380593316018022808581420339613375348441512239784684868311372682404838198978938030358466947594543176698120843523821284) (15659563342428340962140379475514603034738203187912317676371878713714812844265331988834548156365065911367673099440586221750860802182445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (15659563342428340962140379475514603034738203187912317676371878713714812844265331988834548156365065911367673099440586221750860802182445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15659563342428340962140379475514603034738203187912317676371878713714812844265331988834548156365065911367673099440586221750860802182445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1814914267562755380593316018022808581420339613375348441512239784684868311372682404838198978938030358466947594543176698120843523821284 : Int) * (15659563342428340962140379475514603034738203187912317676371878713714812844265331988834548156365065911367673099440586221750860802182445 : Int) = (-3629828535125510761186632036045617162840679226750696883024479569369736622745364809676397957876060716933895189086353396241687047642568 : Int) * 1 * 15659563342428340962140379475514603034738203187912317676371878713714812844265331988834548156365065911367673099440586221750860802182445 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G020082P03LogY * q11EdgeS000G020082P03LogH0)) = N3.frac (-3629828535125510761186632036045617162840679226750696883024479569369736622745364809676397957876060716933895189086353396241687047642568) (15659563342428340962140379475514603034738203187912317676371878713714812844265331988834548156365065911367673099440586221750860802182445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (985771371153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (842004503330336799867060934758860139481547642560354969711375952179050818383538845504155546684938141884261673495706545294916314472296198319055041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (830023933764946862106246805777443437112082050149215858050780857041813883400007866777070042815001775818236688912909039813886356077744761049324101533846632273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (113740256623 : Int) * (4687814795208915329054618701324738495647389022291724283745669852998587829686650136689630342550798076777453247887202707841952845078721 : Int) * (830023933764946862106246805777443437112082050149215858050780857041813883400007866777070042815001775818236688912909039813886356077744761049324101533846632273 : Int) = (533193257808158220424150819072090746553300995915373787602393356745094065805164204224296582864735169666122389275075268547564211124718689176619183 : Int) * 985771371153 * 842004503330336799867060934758860139481547642560354969711375952179050818383538845504155546684938141884261673495706545294916314472296198319055041 := rfl
  have hBridge32 : ((-q11EdgeS000G020082P03LogY) * q11EdgeS000G020082P03LogP6) = N3.frac (533193257808158220424150819072090746553300995915373787602393356745094065805164204224296582864735169666122389275075268547564211124718689176619183) (830023933764946862106246805777443437112082050149215858050780857041813883400007866777070042815001775818236688912909039813886356077744761049324101533846632273) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (985771371153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (985771371153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (971745196184865680549409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-113740256623 : Int) * (-113740256623 : Int) * (971745196184865680549409 : Int) = (12936845976665895364129 : Int) * 985771371153 * 985771371153 := rfl
  have hBridge37 : (q11EdgeS000G020082P03LogY * q11EdgeS000G020082P03LogY) = N3.frac (12936845976665895364129) (971745196184865680549409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G020082P03LogY ^ 2) = (q11EdgeS000G020082P03LogY * q11EdgeS000G020082P03LogY) := pow_two q11EdgeS000G020082P03LogY
  have hBridge39 : (q11EdgeS000G020082P03LogY ^ 2) = N3.frac (12936845976665895364129) (971745196184865680549409) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (971745196184865680549409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (971745196184865680549409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 971745196184865680549409 - (12936845976665895364129 : Int) * 1) * (971745196184865680549409 : Int) = (958808350208199785185280 : Int) * 1 * 971745196184865680549409 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G020082P03LogY ^ 2)) = N3.frac (958808350208199785185280) (971745196184865680549409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (830023933764946862106246805777443437112082050149215858050780857041813883400007866777070042815001775818236688912909039813886356077744761049324101533846632273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (971745196184865680549409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (818973823272792017189241576850989005276086467599080164067849551361404055695738119999183600051693829912998349517249767579365078199658355299694294683783004160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (958808350208199785185280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (533193257808158220424150819072090746553300995915373787602393356745094065805164204224296582864735169666122389275075268547564211124718689176619183 : Int) * 971745196184865680549409 * (818973823272792017189241576850989005276086467599080164067849551361404055695738119999183600051693829912998349517249767579365078199658355299694294683783004160 : Int) = (533193257808158220424150819072090746553300995915373787602393356745094065805164204224296582864735169666122389275075268547564211124718689176619183 : Int) * 830023933764946862106246805777443437112082050149215858050780857041813883400007866777070042815001775818236688912909039813886356077744761049324101533846632273 * (958808350208199785185280 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G020082P03LogY) * q11EdgeS000G020082P03LogP6) / ((1 : Rat) - (q11EdgeS000G020082P03LogY ^ 2))) = N3.frac (533193257808158220424150819072090746553300995915373787602393356745094065805164204224296582864735169666122389275075268547564211124718689176619183) (818973823272792017189241576850989005276086467599080164067849551361404055695738119999183600051693829912998349517249767579365078199658355299694294683783004160) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (818973823272792017189241576850989005276086467599080164067849551361404055695738119999183600051693829912998349517249767579365078199658355299694294683783004160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (409486911636396008594620788425494502638043233799540082033924775680702027847869059999591800025846914956499174758624883789682539099829177649847147341891502080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (533193257808158220424150819072090746553300995915373787602393356745094065805164204224296582864735169666122389275075268547564211124718689176619183 : Int) * (409486911636396008594620788425494502638043233799540082033924775680702027847869059999591800025846914956499174758624883789682539099829177649847147341891502080 : Int) = (533193257808158220424150819072090746553300995915373787602393356745094065805164204224296582864735169666122389275075268547564211124718689176619183 : Int) * 1 * 818973823272792017189241576850989005276086467599080164067849551361404055695738119999183600051693829912998349517249767579365078199658355299694294683783004160 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G020082P03LogY) * q11EdgeS000G020082P03LogP6) / ((1 : Rat) - (q11EdgeS000G020082P03LogY ^ 2)))) = N3.frac (533193257808158220424150819072090746553300995915373787602393356745094065805164204224296582864735169666122389275075268547564211124718689176619183) (409486911636396008594620788425494502638043233799540082033924775680702027847869059999591800025846914956499174758624883789682539099829177649847147341891502080) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G020082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G020082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G020082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G020082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((872031114531 : Int) * 549755813888 - (436015557265 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G020082P03LogUp - q11EdgeS000G020082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (872031114530 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (436015557265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (872031114530 : Int) = (1 : Int) * 1099511627776 * (436015557265 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G020082P03LogUp - q11EdgeS000G020082P03LogDown) / q11EdgeS000G020082P03LogDown) = N3.frac (1) (872031114530) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (15659563342428340962140379475514603034738203187912317676371878713714812844265331988834548156365065911367673099440586221750860802182445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (409486911636396008594620788425494502638043233799540082033924775680702027847869059999591800025846914956499174758624883789682539099829177649847147341891502080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (900871205600071218908165734536087905803695114358988180474634506497544461265311931999101960056863212904298184468974744337301586019624190829663724152161304576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3629828535125510761186632036045617162840679226750696883024479569369736622745364809676397957876060716933895189086353396241687047642568 : Int) * 409486911636396008594620788425494502638043233799540082033924775680702027847869059999591800025846914956499174758624883789682539099829177649847147341891502080 - (533193257808158220424150819072090746553300995915373787602393356745094065805164204224296582864735169666122389275075268547564211124718689176619183 : Int) * 15659563342428340962140379475514603034738203187912317676371878713714812844265331988834548156365065911367673099440586221750860802182445) * (900871205600071218908165734536087905803695114358988180474634506497544461265311931999101960056863212904298184468974744337301586019624190829663724152161304576 : Int) = (-208818594559313277393965725526153320916743913007280235708459421470385882930169388642106982720371559292959398385386501731277968602724678611770012554294262145 : Int) * 15659563342428340962140379475514603034738203187912317676371878713714812844265331988834548156365065911367673099440586221750860802182445 * 409486911636396008594620788425494502638043233799540082033924775680702027847869059999591800025846914956499174758624883789682539099829177649847147341891502080 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G020082P03LogY * q11EdgeS000G020082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G020082P03LogY) * q11EdgeS000G020082P03LogP6) / ((1 : Rat) - (q11EdgeS000G020082P03LogY ^ 2))))) = N3.frac (-208818594559313277393965725526153320916743913007280235708459421470385882930169388642106982720371559292959398385386501731277968602724678611770012554294262145) (900871205600071218908165734536087905803695114358988180474634506497544461265311931999101960056863212904298184468974744337301586019624190829663724152161304576) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G020082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (900871205600071218908165734536087905803695114358988180474634506497544461265311931999101960056863212904298184468974744337301586019624190829663724152161304576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (429568865585361108259280078189891770269248540095800485837285283325931769020706144332457523373061758472584812387931224983835976610004516043502676082688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-208818594559313277393965725526153320916743913007280235708459421470385882930169388642106982720371559292959398385386501731277968602724678611770012554294262145 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 900871205600071218908165734536087905803695114358988180474634506497544461265311931999101960056863212904298184468974744337301586019624190829663724152161304576) * (429568865585361108259280078189891770269248540095800485837285283325931769020706144332457523373061758472584812387931224983835976610004516043502676082688000000000000000000000 : Int) = (495936430864020863011334034854898913206378718339950235335129828744112716146791585424800353887520605482144969859350571417516694939018629480439732966800380765836709365942667 : Int) * 900871205600071218908165734536087905803695114358988180474634506497544461265311931999101960056863212904298184468974744337301586019624190829663724152161304576 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G020082P03LogY * q11EdgeS000G020082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G020082P03LogY) * q11EdgeS000G020082P03LogP6) / ((1 : Rat) - (q11EdgeS000G020082P03LogY ^ 2))))) + ((q11EdgeS000G020082P03LogK : Rat) * L2.lo)) = N3.frac (495936430864020863011334034854898913206378718339950235335129828744112716146791585424800353887520605482144969859350571417516694939018629480439732966800380765836709365942667) (429568865585361108259280078189891770269248540095800485837285283325931769020706144332457523373061758472584812387931224983835976610004516043502676082688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (15659563342428340962140379475514603034738203187912317676371878713714812844265331988834548156365065911367673099440586221750860802182445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (409486911636396008594620788425494502638043233799540082033924775680702027847869059999591800025846914956499174758624883789682539099829177649847147341891502080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4504356028000356094540828672680439529018475571794940902373172532487722306326559659995509800284316064521490922344873721686507930098120954148318620760806522880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3629828535125510761186632036045617162840679226750696883024479569369736622745364809676397957876060716933895189086353396241687047642568 : Int) * 409486911636396008594620788425494502638043233799540082033924775680702027847869059999591800025846914956499174758624883789682539099829177649847147341891502080 + (533193257808158220424150819072090746553300995915373787602393356745094065805164204224296582864735169666122389275075268547564211124718689176619183 : Int) * 15659563342428340962140379475514603034738203187912317676371878713714812844265331988834548156365065911367673099440586221750860802182445) * (4504356028000356094540828672680439529018475571794940902373172532487722306326559659995509800284316064521490922344873721686507930098120954148318620760806522880 : Int) = (-1044092972784836135298049146781435286564133568612228556632158884024676760802454873762821301108923271641772818194277816092338187105576980414106251609585688699 : Int) * 15659563342428340962140379475514603034738203187912317676371878713714812844265331988834548156365065911367673099440586221750860802182445 * 409486911636396008594620788425494502638043233799540082033924775680702027847869059999591800025846914956499174758624883789682539099829177649847147341891502080 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G020082P03LogY * q11EdgeS000G020082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082P03LogY) * q11EdgeS000G020082P03LogP6) / ((1 : Rat) - (q11EdgeS000G020082P03LogY ^ 2))))) = N3.frac (-1044092972784836135298049146781435286564133568612228556632158884024676760802454873762821301108923271641772818194277816092338187105576980414106251609585688699) (4504356028000356094540828672680439529018475571794940902373172532487722306326559659995509800284316064521490922344873721686507930098120954148318620760806522880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4504356028000356094540828672680439529018475571794940902373172532487722306326559659995509800284316064521490922344873721686507930098120954148318620760806522880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (872031114530 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4504356028000356094540828672680439529018475571794940902373172532487722306326559659995509800284316064521490922344873721686507930098120954148318620760806522880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1044092972784836135298049146781435286564133568612228556632158884024676760802454873762821301108923271641772818194277816092338187105576980414106251609585688699 : Int) * 872031114530 + (1 : Int) * 4504356028000356094540828672680439529018475571794940902373172532487722306326559659995509800284316064521490922344873721686507930098120954148318620760806522880) * (4504356028000356094540828672680439529018475571794940902373172532487722306326559659995509800284316064521490922344873721686507930098120954148318620760806522880 : Int) = (-1044092972779670773703780717444659854576291147916833515253812412580024222100926528072948890840356716391607694175624996334740777284073890416905207639001211003 : Int) * 4504356028000356094540828672680439529018475571794940902373172532487722306326559659995509800284316064521490922344873721686507930098120954148318620760806522880 * 872031114530 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G020082P03LogY * q11EdgeS000G020082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082P03LogY) * q11EdgeS000G020082P03LogP6) / ((1 : Rat) - (q11EdgeS000G020082P03LogY ^ 2))))) + ((q11EdgeS000G020082P03LogUp - q11EdgeS000G020082P03LogDown) / q11EdgeS000G020082P03LogDown)) = N3.frac (-1044092972779670773703780717444659854576291147916833515253812412580024222100926528072948890840356716391607694175624996334740777284073890416905207639001211003) (4504356028000356094540828672680439529018475571794940902373172532487722306326559659995509800284316064521490922344873721686507930098120954148318620760806522880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G020082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4504356028000356094540828672680439529018475571794940902373172532487722306326559659995509800284316064521490922344873721686507930098120954148318620760806522880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (429568865585361108259280078189891770269248540095800485837285283325931769020706144332457523373061758472584812387931224983835976610004516043502676082688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1044092972779670773703780717444659854576291147916833515253812412580024222100926528072948890840356716391607694175624996334740777284073890416905207639001211003 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 4504356028000356094540828672680439529018475571794940902373172532487722306326559659995509800284316064521490922344873721686507930098120954148318620760806522880) * (429568865585361108259280078189891770269248540095800485837285283325931769020706144332457523373061758472584812387931224983835976610004516043502676082688000000000000000000000 : Int) = (495936430865632154255369433551999310525839594276928436471387157341705553895764169214870073905349947312701869631219863147509756727028201517690048727667150711963326534514293 : Int) * 4504356028000356094540828672680439529018475571794940902373172532487722306326559659995509800284316064521490922344873721686507930098120954148318620760806522880 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G020082P03LogY * q11EdgeS000G020082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082P03LogY) * q11EdgeS000G020082P03LogP6) / ((1 : Rat) - (q11EdgeS000G020082P03LogY ^ 2))))) + ((q11EdgeS000G020082P03LogUp - q11EdgeS000G020082P03LogDown) / q11EdgeS000G020082P03LogDown)) + ((q11EdgeS000G020082P03LogK : Rat) * L2.hi)) = N3.frac (495936430865632154255369433551999310525839594276928436471387157341705553895764169214870073905349947312701869631219863147509756727028201517690048727667150711963326534514293) (429568865585361108259280078189891770269248540095800485837285283325931769020706144332457523373061758472584812387931224983835976610004516043502676082688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (429568865585361108259280078189891770269248540095800485837285283325931769020706144332457523373061758472584812387931224983835976610004516043502676082688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1269384064018 : Int) * 429568865585361108259280078189891770269248540095800485837285283325931769020706144332457523373061758472584812387931224983835976610004516043502676082688000000000000000000000 ≤ (495936430864020863011334034854898913206378718339950235335129828744112716146791585424800353887520605482144969859350571417516694939018629480439732966800380765836709365942667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 371603111770782484990203555527670110562664017130826457997645661299417165363784818032272032783071727888795008046712623730471143392202897092314768781337805563046649860718592 rfl
  have hInt115 : (495936430864020863011334034854898913206378718339950235335129828744112716146791585424800353887520605482144969859350571417516694939018629480439732966800380765836709365942667 : Int) * 1099511627776 < ((1269384064018 : Int)+1) * 429568865585361108259280078189891770269248540095800485837285283325931769020706144332457523373061758472584812387931224983835976610004516043502676082688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57965753814578623269076522662221659706584522964974027839639622026514603656921326300185490589990030583789804341218601253364833217801618951187907301350194436953350139281407 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G020082P03LogY * q11EdgeS000G020082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G020082P03LogY) * q11EdgeS000G020082P03LogP6) / ((1 : Rat) - (q11EdgeS000G020082P03LogY ^ 2))))) + ((q11EdgeS000G020082P03LogK : Rat) * L2.lo))) = N3.frac (1269384064018) 1099511627776 := root129_rdn_cert (1269384064018 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (429568865585361108259280078189891770269248540095800485837285283325931769020706144332457523373061758472584812387931224983835976610004516043502676082688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1269384064023 : Int)-1) * 429568865585361108259280078189891770269248540095800485837285283325931769020706144332457523373061758472584812387931224983835976610004516043502676082688000000000000000000000 < (495936430865632154255369433551999310525839594276928436471387157341705553895764169214870073905349947312701869631219863147509756727028201517690048727667150711963326534514293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 424961107979915324367090670784877813699360978702252653397120836647595363897069562034553317581169138754543762847874171515676826698412022318914248583578474779623341967802367 rfl
  have hInt119 : (495936430865632154255369433551999310525839594276928436471387157341705553895764169214870073905349947312701869631219863147509756727028201517690048727667150711963326534514293 : Int) * 1099511627776 ≤ (1269384064023 : Int) * 429568865585361108259280078189891770269248540095800485837285283325931769020706144332457523373061758472584812387931224983835976610004516043502676082688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4607757605445783892189407405013956569887561393547832440164446678336405123636582297904205791892619718041049540057053468159149911592493724588427499109525220376658032197632 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G020082P03LogY * q11EdgeS000G020082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082P03LogY) * q11EdgeS000G020082P03LogP6) / ((1 : Rat) - (q11EdgeS000G020082P03LogY ^ 2))))) + ((q11EdgeS000G020082P03LogUp - q11EdgeS000G020082P03LogDown) / q11EdgeS000G020082P03LogDown)) + ((q11EdgeS000G020082P03LogK : Rat) * L2.hi))) = N3.frac (1269384064023) 1099511627776 := root129_rup_cert (1269384064023 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G020082P03LogPositive.lo = N3.frac (634692032009) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G020082P03LogPositive.hi = N3.frac (1269384064023) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1269384064018 : Int) * 549755813888 = (634692032009 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G020082P03LogY * q11EdgeS000G020082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G020082P03LogY) * q11EdgeS000G020082P03LogP6) / ((1 : Rat) - (q11EdgeS000G020082P03LogY ^ 2))))) + ((q11EdgeS000G020082P03LogK : Rat) * L2.lo))) = q11EdgeS000G020082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1269384064023 : Int) * 1099511627776 = (1269384064023 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G020082P03LogY * q11EdgeS000G020082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082P03LogY) * q11EdgeS000G020082P03LogP6) / ((1 : Rat) - (q11EdgeS000G020082P03LogY ^ 2))))) + ((q11EdgeS000G020082P03LogUp - q11EdgeS000G020082P03LogDown) / q11EdgeS000G020082P03LogDown)) + ((q11EdgeS000G020082P03LogK : Rat) * L2.hi))) = q11EdgeS000G020082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G020082P03LogValue : QI := ⟨((634692032009 : Rat) / 549755813888), ((1269384064023 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G020082P03LogValue_exact : logI q11EdgeS000G020082P03LogArgument = q11EdgeS000G020082P03LogValue := by
  refine q11LogI082_exact q11EdgeS000G020082P03LogArgument q11EdgeS000G020082P03LogK q11EdgeS000G020082P03LogPositive q11EdgeS000G020082P03LogValue q11EdgeS000G020082P03LogK_exact q11EdgeS000G020082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P03LogArgument = N3.frac (4959374620789790761890289937258983344936561) (1563272792447530548980880175100096251562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1563272792447530548980880175100096251562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563272792447530548980880175100096251562499 rfl
  have hInt7 : (0 : Int) * 1563272792447530548980880175100096251562500 < (4959374620789790761890289937258983344936561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4959374620789790761890289937258983344936560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G020082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G020082P03LogPositive.lo = N3.frac (634692032009) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G020082P03LogPositive.hi = N3.frac (1269384064023) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G020082P03LogValue.lo = N3.frac (634692032009) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G020082P03LogValue.hi = N3.frac (1269384064023) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (634692032009 : Int) * 549755813888 = (634692032009 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G020082P03LogPositive.lo = q11EdgeS000G020082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1269384064023 : Int) * 1099511627776 = (1269384064023 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G020082P03LogPositive.hi = q11EdgeS000G020082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G020082P03AtanMagnitude : Rat := ((742170134046571411277 : Rat) / 15003888212500000000)
def q11EdgeS000G020082P03AtanReduced : Rat := ((15003888212500000000 : Rat) / 742170134046571411277)
def q11EdgeS000G020082P03AtanRatio : Rat := ((15003888212500000000 : Rat) / 742170134046571411277)
def q11EdgeS000G020082P03AtanDown : Rat := ((22227988967 : Rat) / 1099511627776)
def q11EdgeS000G020082P03AtanUp : Rat := ((2778498621 : Rat) / 137438953472)
def q11EdgeS000G020082P03AtanIndex : Nat := 0
theorem q11EdgeS000G020082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G020082P03AtanArgument = q11EdgeS000G020082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G020082P03AtanArgument = N3.frac (742170134046571411277) (15003888212500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15003888212500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15003888212499999999 rfl
  have hInt5 : (0 : Int) * 15003888212500000000 ≤ (742170134046571411277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 742170134046571411277 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G020082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G020082P03AtanMagnitude = N3.frac (742170134046571411277) (15003888212500000000) := rfl
  have hInt8 : (15003888212500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15003888212500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (742170134046571411277 : Int) * 15003888212500000000 = (742170134046571411277 : Int) * 15003888212500000000 := rfl
  have hBridge11 : q11EdgeS000G020082P03AtanArgument = q11EdgeS000G020082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G020082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G020082P03AtanMagnitude = q11EdgeS000G020082P03AtanReduced := by
  have hBridge1 : q11EdgeS000G020082P03AtanMagnitude = N3.frac (742170134046571411277) (15003888212500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15003888212500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15003888212499999999 rfl
  have hInt5 : (1 : Int) * 15003888212500000000 < (742170134046571411277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 727166245834071411276 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G020082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (15003888212500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (742170134046571411277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (742170134046571411277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 15003888212500000000 * (742170134046571411277 : Int) = (15003888212500000000 : Int) * 1 * (742170134046571411277 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G020082P03AtanMagnitude) = N3.frac (15003888212500000000) (742170134046571411277) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G020082P03AtanReduced = N3.frac (15003888212500000000) (742170134046571411277) := rfl
  have hInt14 : (742170134046571411277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (742170134046571411277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (15003888212500000000 : Int) * 742170134046571411277 = (15003888212500000000 : Int) * 742170134046571411277 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G020082P03AtanMagnitude) = q11EdgeS000G020082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G020082P03AtanIndex_exact : atIdx q11EdgeS000G020082P03AtanReduced = q11EdgeS000G020082P03AtanIndex := by
  have hBridge1 : q11EdgeS000G020082P03AtanReduced = N3.frac (15003888212500000000) (742170134046571411277) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (742170134046571411277 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 742170134046571411276 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (15003888212500000000 : Int) * 8 < (1 : Int) * 742170134046571411277 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 622139028346571411276 rfl
  have hBridge13 : q11EdgeS000G020082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G020082P03AtanIndex]
theorem q11EdgeS000G020082P03AtanRatio_exact : (q11EdgeS000G020082P03AtanReduced - (q11EdgeS000G020082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G020082P03AtanReduced * ((q11EdgeS000G020082P03AtanIndex : Rat) / 4)) = q11EdgeS000G020082P03AtanRatio := by
  have hBridge1 : q11EdgeS000G020082P03AtanReduced = N3.frac (15003888212500000000) (742170134046571411277) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G020082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G020082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G020082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G020082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (742170134046571411277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (742170134046571411277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((15003888212500000000 : Int) * 1 - (0 : Int) * 742170134046571411277) * (742170134046571411277 : Int) = (15003888212500000000 : Int) * 742170134046571411277 * 1 := rfl
  have hBridge16 : (q11EdgeS000G020082P03AtanReduced - ((q11EdgeS000G020082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (15003888212500000000) (742170134046571411277) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (742170134046571411277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15003888212500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 742170134046571411277 * 1 := rfl
  have hBridge22 : (q11EdgeS000G020082P03AtanReduced * ((q11EdgeS000G020082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G020082P03AtanReduced * ((q11EdgeS000G020082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (742170134046571411277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (742170134046571411277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (15003888212500000000 : Int) * 1 * (742170134046571411277 : Int) = (15003888212500000000 : Int) * 742170134046571411277 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G020082P03AtanReduced - ((q11EdgeS000G020082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G020082P03AtanReduced * ((q11EdgeS000G020082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (15003888212500000000) (742170134046571411277) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G020082P03AtanRatio = N3.frac (15003888212500000000) (742170134046571411277) := rfl
  have hInt35 : (742170134046571411277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (742170134046571411277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (15003888212500000000 : Int) * 742170134046571411277 = (15003888212500000000 : Int) * 742170134046571411277 := rfl
  have hBridge38 : ((q11EdgeS000G020082P03AtanReduced - ((q11EdgeS000G020082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G020082P03AtanReduced * ((q11EdgeS000G020082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G020082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G020082P03AtanDown_exact : rdn q11EdgeS000G020082P03AtanRatio = q11EdgeS000G020082P03AtanDown := by
  have hBridge1 : q11EdgeS000G020082P03AtanRatio = N3.frac (15003888212500000000) (742170134046571411277) := rfl
  have hInt2 : 0 < (742170134046571411277 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (22227988967 : Int) * 742170134046571411277 ≤ (15003888212500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 270913596357224619141 rfl
  have hInt4 : (15003888212500000000 : Int) * 1099511627776 < ((22227988967 : Int)+1) * 742170134046571411277 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 471256537689346792135 rfl
  have hBridge5 : (rdn q11EdgeS000G020082P03AtanRatio) = N3.frac (22227988967) 1099511627776 := root129_rdn_cert (22227988967 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G020082P03AtanDown = N3.frac (22227988967) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22227988967 : Int) * 1099511627776 = (22227988967 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G020082P03AtanRatio) = q11EdgeS000G020082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G020082P03AtanUp_exact : rup q11EdgeS000G020082P03AtanRatio = q11EdgeS000G020082P03AtanUp := by
  have hBridge1 : q11EdgeS000G020082P03AtanRatio = N3.frac (15003888212500000000) (742170134046571411277) := rfl
  have hInt2 : 0 < (742170134046571411277 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((22227988968 : Int)-1) * 742170134046571411277 < (15003888212500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 270913596357224619140 rfl
  have hInt4 : (15003888212500000000 : Int) * 1099511627776 ≤ (22227988968 : Int) * 742170134046571411277 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 471256537689346792136 rfl
  have hBridge5 : (rup q11EdgeS000G020082P03AtanRatio) = N3.frac (22227988968) 1099511627776 := root129_rup_cert (22227988968 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G020082P03AtanUp = N3.frac (2778498621) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22227988968 : Int) * 137438953472 = (2778498621 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G020082P03AtanRatio) = q11EdgeS000G020082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G020082P03AtanH0 : Rat := ((8946277190281683114891258136283609794409867693395793123116242450182930397325491419572253972585251900763474903307131178208693 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G020082P03AtanH1 : Rat := ((2466460234849024758152766767116954039693809493450848637950466377873033177189606522864335698854924923 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G020082P03AtanH2 : Rat := ((1224067688076868764770049684599107754160206890048384629028728344816212873813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G020082P03AtanH3 : Rat := ((144642684582713218111406366611938589983234840103519 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G020082P03AtanH4 : Rat := ((13293737264319267258224135 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G020082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G020082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G020082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G020082P03AtanP1 : Rat := ((494083493517073727089 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G020082P03AtanP2 : Rat := ((244118498566036235704688922999709652413921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G020082P03AtanP3 : Rat := ((120614920603649936406455077939355780819279173544567837218405969 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G020082P03AtanP4 : Rat := ((59593841342135835668002283010587704705284531310875728399410763695886741902314594241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G020082P03AtanP5 : Rat := ((29444333322424691421649266890409293618885084909224563695633201072652319187181069681721761012992605094449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G020082P03AtanP6 : Rat := ((14547959072224777939732579142015584445249772277751915922944415219718343711041431084596868667244294653899575300139273294828961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G020082P03AtanH6_exact : hsum (-q11EdgeS000G020082P03AtanDown ^ 2) 6 0 = q11EdgeS000G020082P03AtanH6 := by
  have hBridge1 : q11EdgeS000G020082P03AtanDown = N3.frac (22227988967) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22227988967 : Int) * (22227988967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (494083493517073727089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G020082P03AtanDown * q11EdgeS000G020082P03AtanDown) = N3.frac (494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P03AtanDown ^ 2) = (q11EdgeS000G020082P03AtanDown * q11EdgeS000G020082P03AtanDown) := pow_two q11EdgeS000G020082P03AtanDown
  have hBridge8 : (q11EdgeS000G020082P03AtanDown ^ 2) = N3.frac (494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P03AtanDown ^ 2)) = N3.frac (-494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G020082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G020082P03AtanH5_exact : hsum (-q11EdgeS000G020082P03AtanDown ^ 2) 5 1 = q11EdgeS000G020082P03AtanH5 := by
  have hBridge1 : q11EdgeS000G020082P03AtanDown = N3.frac (22227988967) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22227988967 : Int) * (22227988967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (494083493517073727089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G020082P03AtanDown * q11EdgeS000G020082P03AtanDown) = N3.frac (494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P03AtanDown ^ 2) = (q11EdgeS000G020082P03AtanDown * q11EdgeS000G020082P03AtanDown) := pow_two q11EdgeS000G020082P03AtanDown
  have hBridge8 : (q11EdgeS000G020082P03AtanDown ^ 2) = N3.frac (494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P03AtanDown ^ 2)) = N3.frac (-494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-494083493517073727089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P03AtanDown ^ 2)) * q11EdgeS000G020082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G020082P03AtanDown ^ 2)) * q11EdgeS000G020082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G020082P03AtanDown ^ 2)) * q11EdgeS000G020082P03AtanH6)) = q11EdgeS000G020082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P03AtanDown ^ 2) 5 0 q11EdgeS000G020082P03AtanH6 q11EdgeS000G020082P03AtanH5 q11EdgeS000G020082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2496cadbf9970c4c : q11EdgeS000G020082P03AtanH4 = N3.frac (13293737264319267258224135) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G020082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P03AtanH4_exact : hsum (-q11EdgeS000G020082P03AtanDown ^ 2) 4 2 = q11EdgeS000G020082P03AtanH4 := by
  have hBridge1 : q11EdgeS000G020082P03AtanDown = N3.frac (22227988967) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22227988967 : Int) * (22227988967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (494083493517073727089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G020082P03AtanDown * q11EdgeS000G020082P03AtanDown) = N3.frac (494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P03AtanDown ^ 2) = (q11EdgeS000G020082P03AtanDown * q11EdgeS000G020082P03AtanDown) := pow_two q11EdgeS000G020082P03AtanDown
  have hBridge8 : (q11EdgeS000G020082P03AtanDown ^ 2) = N3.frac (494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P03AtanDown ^ 2)) = N3.frac (-494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P03AtanH4 = N3.frac (13293737264319267258224135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2496cadbf9970c4c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-494083493517073727089 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-494083493517073727089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P03AtanDown ^ 2)) * q11EdgeS000G020082P03AtanH5) = N3.frac (-494083493517073727089) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-494083493517073727089 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293737264319267258224135 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G020082P03AtanDown ^ 2)) * q11EdgeS000G020082P03AtanH5)) = N3.frac (13293737264319267258224135) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293737264319267258224135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293737264319267258224135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G020082P03AtanDown ^ 2)) * q11EdgeS000G020082P03AtanH5)) = q11EdgeS000G020082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P03AtanDown ^ 2) 4 1 q11EdgeS000G020082P03AtanH5 q11EdgeS000G020082P03AtanH4 q11EdgeS000G020082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bbffa843d9655c29 : q11EdgeS000G020082P03AtanH3 = N3.frac (144642684582713218111406366611938589983234840103519) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G020082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P03AtanH3_exact : hsum (-q11EdgeS000G020082P03AtanDown ^ 2) 3 3 = q11EdgeS000G020082P03AtanH3 := by
  have hBridge1 : q11EdgeS000G020082P03AtanDown = N3.frac (22227988967) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22227988967 : Int) * (22227988967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (494083493517073727089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G020082P03AtanDown * q11EdgeS000G020082P03AtanDown) = N3.frac (494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P03AtanDown ^ 2) = (q11EdgeS000G020082P03AtanDown * q11EdgeS000G020082P03AtanDown) := pow_two q11EdgeS000G020082P03AtanDown
  have hBridge8 : (q11EdgeS000G020082P03AtanDown ^ 2) = N3.frac (494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P03AtanDown ^ 2)) = N3.frac (-494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P03AtanH3 = N3.frac (144642684582713218111406366611938589983234840103519) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bbffa843d9655c29
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P03AtanH4 = N3.frac (13293737264319267258224135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2496cadbf9970c4c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-494083493517073727089 : Int) * (13293737264319267258224135 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-6568216149452970108347403853346994671783093015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P03AtanDown ^ 2)) * q11EdgeS000G020082P03AtanH4) = N3.frac (-6568216149452970108347403853346994671783093015) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-6568216149452970108347403853346994671783093015 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144642684582713218111406366611938589983234840103519 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G020082P03AtanDown ^ 2)) * q11EdgeS000G020082P03AtanH4)) = N3.frac (144642684582713218111406366611938589983234840103519) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144642684582713218111406366611938589983234840103519 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144642684582713218111406366611938589983234840103519 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G020082P03AtanDown ^ 2)) * q11EdgeS000G020082P03AtanH4)) = q11EdgeS000G020082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P03AtanDown ^ 2) 3 2 q11EdgeS000G020082P03AtanH4 q11EdgeS000G020082P03AtanH3 q11EdgeS000G020082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7b5fc9db46a6f2ce : q11EdgeS000G020082P03AtanH2 = N3.frac (1224067688076868764770049684599107754160206890048384629028728344816212873813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G020082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P03AtanH2_exact : hsum (-q11EdgeS000G020082P03AtanDown ^ 2) 2 4 = q11EdgeS000G020082P03AtanH2 := by
  have hBridge1 : q11EdgeS000G020082P03AtanDown = N3.frac (22227988967) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22227988967 : Int) * (22227988967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (494083493517073727089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G020082P03AtanDown * q11EdgeS000G020082P03AtanDown) = N3.frac (494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P03AtanDown ^ 2) = (q11EdgeS000G020082P03AtanDown * q11EdgeS000G020082P03AtanDown) := pow_two q11EdgeS000G020082P03AtanDown
  have hBridge8 : (q11EdgeS000G020082P03AtanDown ^ 2) = N3.frac (494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P03AtanDown ^ 2)) = N3.frac (-494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P03AtanH2 = N3.frac (1224067688076868764770049684599107754160206890048384629028728344816212873813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7b5fc9db46a6f2ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P03AtanH3 = N3.frac (144642684582713218111406366611938589983234840103519) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bbffa843d9655c29
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-494083493517073727089 : Int) * (144642684582713218111406366611938589983234840103519 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-71465562910315126235096683146955461647890097283861789908950535914526191 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P03AtanDown ^ 2)) * q11EdgeS000G020082P03AtanH3) = N3.frac (-71465562910315126235096683146955461647890097283861789908950535914526191) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-71465562910315126235096683146955461647890097283861789908950535914526191 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224067688076868764770049684599107754160206890048384629028728344816212873813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G020082P03AtanDown ^ 2)) * q11EdgeS000G020082P03AtanH3)) = N3.frac (1224067688076868764770049684599107754160206890048384629028728344816212873813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224067688076868764770049684599107754160206890048384629028728344816212873813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224067688076868764770049684599107754160206890048384629028728344816212873813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G020082P03AtanDown ^ 2)) * q11EdgeS000G020082P03AtanH3)) = q11EdgeS000G020082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P03AtanDown ^ 2) 2 3 q11EdgeS000G020082P03AtanH3 q11EdgeS000G020082P03AtanH2 q11EdgeS000G020082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_996df149d56b1756 : q11EdgeS000G020082P03AtanH1 = N3.frac (2466460234849024758152766767116954039693809493450848637950466377873033177189606522864335698854924923) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G020082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P03AtanH1_exact : hsum (-q11EdgeS000G020082P03AtanDown ^ 2) 1 5 = q11EdgeS000G020082P03AtanH1 := by
  have hBridge1 : q11EdgeS000G020082P03AtanDown = N3.frac (22227988967) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22227988967 : Int) * (22227988967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (494083493517073727089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G020082P03AtanDown * q11EdgeS000G020082P03AtanDown) = N3.frac (494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P03AtanDown ^ 2) = (q11EdgeS000G020082P03AtanDown * q11EdgeS000G020082P03AtanDown) := pow_two q11EdgeS000G020082P03AtanDown
  have hBridge8 : (q11EdgeS000G020082P03AtanDown ^ 2) = N3.frac (494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P03AtanDown ^ 2)) = N3.frac (-494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P03AtanH1 = N3.frac (2466460234849024758152766767116954039693809493450848637950466377873033177189606522864335698854924923) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_996df149d56b1756
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P03AtanH2 = N3.frac (1224067688076868764770049684599107754160206890048384629028728344816212873813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7b5fc9db46a6f2ce
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-494083493517073727089 : Int) * (1224067688076868764770049684599107754160206890048384629028728344816212873813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-604791639626387013483303508878652672314229871085311338366679161630606087033312412185511556820357 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P03AtanDown ^ 2)) * q11EdgeS000G020082P03AtanH2) = N3.frac (-604791639626387013483303508878652672314229871085311338366679161630606087033312412185511556820357) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-604791639626387013483303508878652672314229871085311338366679161630606087033312412185511556820357 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466460234849024758152766767116954039693809493450848637950466377873033177189606522864335698854924923 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G020082P03AtanDown ^ 2)) * q11EdgeS000G020082P03AtanH2)) = N3.frac (2466460234849024758152766767116954039693809493450848637950466377873033177189606522864335698854924923) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466460234849024758152766767116954039693809493450848637950466377873033177189606522864335698854924923 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466460234849024758152766767116954039693809493450848637950466377873033177189606522864335698854924923 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G020082P03AtanDown ^ 2)) * q11EdgeS000G020082P03AtanH2)) = q11EdgeS000G020082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P03AtanDown ^ 2) 1 4 q11EdgeS000G020082P03AtanH2 q11EdgeS000G020082P03AtanH1 q11EdgeS000G020082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5304c7354573366c : q11EdgeS000G020082P03AtanH0 = N3.frac (8946277190281683114891258136283609794409867693395793123116242450182930397325491419572253972585251900763474903307131178208693) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G020082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P03AtanH0_exact : hsum (-q11EdgeS000G020082P03AtanDown ^ 2) 0 6 = q11EdgeS000G020082P03AtanH0 := by
  have hBridge1 : q11EdgeS000G020082P03AtanDown = N3.frac (22227988967) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22227988967 : Int) * (22227988967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (494083493517073727089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G020082P03AtanDown * q11EdgeS000G020082P03AtanDown) = N3.frac (494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P03AtanDown ^ 2) = (q11EdgeS000G020082P03AtanDown * q11EdgeS000G020082P03AtanDown) := pow_two q11EdgeS000G020082P03AtanDown
  have hBridge8 : (q11EdgeS000G020082P03AtanDown ^ 2) = N3.frac (494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P03AtanDown ^ 2)) = N3.frac (-494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P03AtanH0 = N3.frac (8946277190281683114891258136283609794409867693395793123116242450182930397325491419572253972585251900763474903307131178208693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5304c7354573366c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P03AtanH1 = N3.frac (2466460234849024758152766767116954039693809493450848637950466377873033177189606522864335698854924923) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_996df149d56b1756
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-494083493517073727089 : Int) * (2466460234849024758152766767116954039693809493450848637950466377873033177189606522864335698854924923 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1218637289455148266501794706826350142562878757466348841992220230413612962863319819467176530425685161929587578438886339147 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P03AtanDown ^ 2)) * q11EdgeS000G020082P03AtanH1) = N3.frac (-1218637289455148266501794706826350142562878757466348841992220230413612962863319819467176530425685161929587578438886339147) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1218637289455148266501794706826350142562878757466348841992220230413612962863319819467176530425685161929587578438886339147 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946277190281683114891258136283609794409867693395793123116242450182930397325491419572253972585251900763474903307131178208693 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G020082P03AtanDown ^ 2)) * q11EdgeS000G020082P03AtanH1)) = N3.frac (8946277190281683114891258136283609794409867693395793123116242450182930397325491419572253972585251900763474903307131178208693) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946277190281683114891258136283609794409867693395793123116242450182930397325491419572253972585251900763474903307131178208693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946277190281683114891258136283609794409867693395793123116242450182930397325491419572253972585251900763474903307131178208693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G020082P03AtanDown ^ 2)) * q11EdgeS000G020082P03AtanH1)) = q11EdgeS000G020082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P03AtanDown ^ 2) 0 5 q11EdgeS000G020082P03AtanH1 q11EdgeS000G020082P03AtanH0 q11EdgeS000G020082P03AtanH1_exact hBridge33
theorem q11EdgeS000G020082P03AtanP0_exact : (q11EdgeS000G020082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G020082P03AtanP0 := by
  have hBridge1 : q11EdgeS000G020082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G020082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c563da727078f776 : q11EdgeS000G020082P03AtanP1 = N3.frac (494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G020082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P03AtanP1_exact : (q11EdgeS000G020082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G020082P03AtanP1 := by
  have hBridge1 : q11EdgeS000G020082P03AtanP1 = N3.frac (494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c563da727078f776
  have hBridge2 : q11EdgeS000G020082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G020082P03AtanDown = N3.frac (22227988967) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22227988967 : Int) * (22227988967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (494083493517073727089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G020082P03AtanDown * q11EdgeS000G020082P03AtanDown) = N3.frac (494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P03AtanDown ^ 2) = (q11EdgeS000G020082P03AtanDown * q11EdgeS000G020082P03AtanDown) := pow_two q11EdgeS000G020082P03AtanDown
  have hBridge10 : (q11EdgeS000G020082P03AtanDown ^ 2) = N3.frac (494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (494083493517073727089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (494083493517073727089 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P03AtanP0 * (q11EdgeS000G020082P03AtanDown ^ 2)) = N3.frac (494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (494083493517073727089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (494083493517073727089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P03AtanP0 * (q11EdgeS000G020082P03AtanDown ^ 2)) = q11EdgeS000G020082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P03AtanDown ^ 2) 0 q11EdgeS000G020082P03AtanP0 q11EdgeS000G020082P03AtanP1 q11EdgeS000G020082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_779f5264f0e613f4 : q11EdgeS000G020082P03AtanP2 = N3.frac (244118498566036235704688922999709652413921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G020082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P03AtanP2_exact : (q11EdgeS000G020082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G020082P03AtanP2 := by
  have hBridge1 : q11EdgeS000G020082P03AtanP2 = N3.frac (244118498566036235704688922999709652413921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_779f5264f0e613f4
  have hBridge2 : q11EdgeS000G020082P03AtanP1 = N3.frac (494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c563da727078f776
  have hBridge3 : q11EdgeS000G020082P03AtanDown = N3.frac (22227988967) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22227988967 : Int) * (22227988967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (494083493517073727089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G020082P03AtanDown * q11EdgeS000G020082P03AtanDown) = N3.frac (494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P03AtanDown ^ 2) = (q11EdgeS000G020082P03AtanDown * q11EdgeS000G020082P03AtanDown) := pow_two q11EdgeS000G020082P03AtanDown
  have hBridge10 : (q11EdgeS000G020082P03AtanDown ^ 2) = N3.frac (494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (494083493517073727089 : Int) * (494083493517073727089 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (244118498566036235704688922999709652413921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P03AtanP1 * (q11EdgeS000G020082P03AtanDown ^ 2)) = N3.frac (244118498566036235704688922999709652413921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (244118498566036235704688922999709652413921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (244118498566036235704688922999709652413921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P03AtanP1 * (q11EdgeS000G020082P03AtanDown ^ 2)) = q11EdgeS000G020082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P03AtanDown ^ 2) 1 q11EdgeS000G020082P03AtanP1 q11EdgeS000G020082P03AtanP2 q11EdgeS000G020082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_674e3e422cd0b0ab : q11EdgeS000G020082P03AtanP3 = N3.frac (120614920603649936406455077939355780819279173544567837218405969) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G020082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P03AtanP3_exact : (q11EdgeS000G020082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G020082P03AtanP3 := by
  have hBridge1 : q11EdgeS000G020082P03AtanP3 = N3.frac (120614920603649936406455077939355780819279173544567837218405969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_674e3e422cd0b0ab
  have hBridge2 : q11EdgeS000G020082P03AtanP2 = N3.frac (244118498566036235704688922999709652413921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_779f5264f0e613f4
  have hBridge3 : q11EdgeS000G020082P03AtanDown = N3.frac (22227988967) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22227988967 : Int) * (22227988967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (494083493517073727089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G020082P03AtanDown * q11EdgeS000G020082P03AtanDown) = N3.frac (494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P03AtanDown ^ 2) = (q11EdgeS000G020082P03AtanDown * q11EdgeS000G020082P03AtanDown) := pow_two q11EdgeS000G020082P03AtanDown
  have hBridge10 : (q11EdgeS000G020082P03AtanDown ^ 2) = N3.frac (494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (244118498566036235704688922999709652413921 : Int) * (494083493517073727089 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (120614920603649936406455077939355780819279173544567837218405969 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P03AtanP2 * (q11EdgeS000G020082P03AtanDown ^ 2)) = N3.frac (120614920603649936406455077939355780819279173544567837218405969) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (120614920603649936406455077939355780819279173544567837218405969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (120614920603649936406455077939355780819279173544567837218405969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P03AtanP2 * (q11EdgeS000G020082P03AtanDown ^ 2)) = q11EdgeS000G020082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P03AtanDown ^ 2) 2 q11EdgeS000G020082P03AtanP2 q11EdgeS000G020082P03AtanP3 q11EdgeS000G020082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_10d37a0453c9e62c : q11EdgeS000G020082P03AtanP4 = N3.frac (59593841342135835668002283010587704705284531310875728399410763695886741902314594241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G020082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P03AtanP4_exact : (q11EdgeS000G020082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G020082P03AtanP4 := by
  have hBridge1 : q11EdgeS000G020082P03AtanP4 = N3.frac (59593841342135835668002283010587704705284531310875728399410763695886741902314594241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_10d37a0453c9e62c
  have hBridge2 : q11EdgeS000G020082P03AtanP3 = N3.frac (120614920603649936406455077939355780819279173544567837218405969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_674e3e422cd0b0ab
  have hBridge3 : q11EdgeS000G020082P03AtanDown = N3.frac (22227988967) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22227988967 : Int) * (22227988967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (494083493517073727089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G020082P03AtanDown * q11EdgeS000G020082P03AtanDown) = N3.frac (494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P03AtanDown ^ 2) = (q11EdgeS000G020082P03AtanDown * q11EdgeS000G020082P03AtanDown) := pow_two q11EdgeS000G020082P03AtanDown
  have hBridge10 : (q11EdgeS000G020082P03AtanDown ^ 2) = N3.frac (494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (120614920603649936406455077939355780819279173544567837218405969 : Int) * (494083493517073727089 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (59593841342135835668002283010587704705284531310875728399410763695886741902314594241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P03AtanP3 * (q11EdgeS000G020082P03AtanDown ^ 2)) = N3.frac (59593841342135835668002283010587704705284531310875728399410763695886741902314594241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59593841342135835668002283010587704705284531310875728399410763695886741902314594241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (59593841342135835668002283010587704705284531310875728399410763695886741902314594241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P03AtanP3 * (q11EdgeS000G020082P03AtanDown ^ 2)) = q11EdgeS000G020082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P03AtanDown ^ 2) 3 q11EdgeS000G020082P03AtanP3 q11EdgeS000G020082P03AtanP4 q11EdgeS000G020082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dfeacbf866ecaa22 : q11EdgeS000G020082P03AtanP5 = N3.frac (29444333322424691421649266890409293618885084909224563695633201072652319187181069681721761012992605094449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G020082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P03AtanP5_exact : (q11EdgeS000G020082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G020082P03AtanP5 := by
  have hBridge1 : q11EdgeS000G020082P03AtanP5 = N3.frac (29444333322424691421649266890409293618885084909224563695633201072652319187181069681721761012992605094449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dfeacbf866ecaa22
  have hBridge2 : q11EdgeS000G020082P03AtanP4 = N3.frac (59593841342135835668002283010587704705284531310875728399410763695886741902314594241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_10d37a0453c9e62c
  have hBridge3 : q11EdgeS000G020082P03AtanDown = N3.frac (22227988967) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22227988967 : Int) * (22227988967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (494083493517073727089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G020082P03AtanDown * q11EdgeS000G020082P03AtanDown) = N3.frac (494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P03AtanDown ^ 2) = (q11EdgeS000G020082P03AtanDown * q11EdgeS000G020082P03AtanDown) := pow_two q11EdgeS000G020082P03AtanDown
  have hBridge10 : (q11EdgeS000G020082P03AtanDown ^ 2) = N3.frac (494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59593841342135835668002283010587704705284531310875728399410763695886741902314594241 : Int) * (494083493517073727089 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (29444333322424691421649266890409293618885084909224563695633201072652319187181069681721761012992605094449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P03AtanP4 * (q11EdgeS000G020082P03AtanDown ^ 2)) = N3.frac (29444333322424691421649266890409293618885084909224563695633201072652319187181069681721761012992605094449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29444333322424691421649266890409293618885084909224563695633201072652319187181069681721761012992605094449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (29444333322424691421649266890409293618885084909224563695633201072652319187181069681721761012992605094449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P03AtanP4 * (q11EdgeS000G020082P03AtanDown ^ 2)) = q11EdgeS000G020082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P03AtanDown ^ 2) 4 q11EdgeS000G020082P03AtanP4 q11EdgeS000G020082P03AtanP5 q11EdgeS000G020082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1cc98e3b5d16726b : q11EdgeS000G020082P03AtanP6 = N3.frac (14547959072224777939732579142015584445249772277751915922944415219718343711041431084596868667244294653899575300139273294828961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G020082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P03AtanP6_exact : (q11EdgeS000G020082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G020082P03AtanP6 := by
  have hBridge1 : q11EdgeS000G020082P03AtanP6 = N3.frac (14547959072224777939732579142015584445249772277751915922944415219718343711041431084596868667244294653899575300139273294828961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1cc98e3b5d16726b
  have hBridge2 : q11EdgeS000G020082P03AtanP5 = N3.frac (29444333322424691421649266890409293618885084909224563695633201072652319187181069681721761012992605094449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dfeacbf866ecaa22
  have hBridge3 : q11EdgeS000G020082P03AtanDown = N3.frac (22227988967) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22227988967 : Int) * (22227988967 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (494083493517073727089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G020082P03AtanDown * q11EdgeS000G020082P03AtanDown) = N3.frac (494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P03AtanDown ^ 2) = (q11EdgeS000G020082P03AtanDown * q11EdgeS000G020082P03AtanDown) := pow_two q11EdgeS000G020082P03AtanDown
  have hBridge10 : (q11EdgeS000G020082P03AtanDown ^ 2) = N3.frac (494083493517073727089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29444333322424691421649266890409293618885084909224563695633201072652319187181069681721761012992605094449 : Int) * (494083493517073727089 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (14547959072224777939732579142015584445249772277751915922944415219718343711041431084596868667244294653899575300139273294828961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P03AtanP5 * (q11EdgeS000G020082P03AtanDown ^ 2)) = N3.frac (14547959072224777939732579142015584445249772277751915922944415219718343711041431084596868667244294653899575300139273294828961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14547959072224777939732579142015584445249772277751915922944415219718343711041431084596868667244294653899575300139273294828961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (14547959072224777939732579142015584445249772277751915922944415219718343711041431084596868667244294653899575300139273294828961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P03AtanP5 * (q11EdgeS000G020082P03AtanDown ^ 2)) = q11EdgeS000G020082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P03AtanDown ^ 2) 5 q11EdgeS000G020082P03AtanP5 q11EdgeS000G020082P03AtanP6 q11EdgeS000G020082P03AtanP5_exact hBridge19
def q11EdgeS000G020082P03AtanSeries : QI := ⟨((3125255499978537180906231048597005102591407692972445837686011263590105786605172365909031749189335198930632803875644412863649069648023190335960491653908887798273 : Rat) / (45045 * 2 ^ 520)), ((3125255500119156344357455885744675124654346486482378735811088995544037996935116594063919183485910228713089988296360118414726628500400191059334763736523036655103 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G020082P03AtanShifted : QI := ⟨((3125255499978537180906231048597005102591407692972445837686011263590105786605172365909031749189335198930632803875644412863649069648023190335960491653908887798273 : Rat) / (45045 * 2 ^ 520)), ((3125255500119156344357455885744675124654346486482378735811088995544037996935116594063919183485910228713089988296360118414726628500400191059334763736523036655103 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G020082P03AtanPositive : QI := ⟨((4572665077638679198152082436248420818311272104960107030636335438045246583056042873512140211461404048271405151494577177902761048694584660066159394918936889649331768644915530557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4572665077641361295858386735863310503152262898135737338631270130708273777856331612610735247320262987860945803425475915936503158750869567194475886464732945241070917600469218499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G020082P03AtanValue : QI := ⟨((1704883864633 : Rat) / 1099511627776), ((1704883864635 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9e04f6a3a410c65d : q11EdgeS000G020082P03AtanSeries.lo = N3.frac (3125255499978537180906231048597005102591407692972445837686011263590105786605172365909031749189335198930632803875644412863649069648023190335960491653908887798273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G020082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6a37867afa318ced : q11EdgeS000G020082P03AtanSeries.hi = N3.frac (3125255500119156344357455885744675124654346486482378735811088995544037996935116594063919183485910228713089988296360118414726628500400191059334763736523036655103) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G020082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P03AtanSeries_exact : atser q11EdgeS000G020082P03AtanRatio = q11EdgeS000G020082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G020082P03AtanRatio q11EdgeS000G020082P03AtanDown q11EdgeS000G020082P03AtanUp q11EdgeS000G020082P03AtanH0 q11EdgeS000G020082P03AtanP6 q11EdgeS000G020082P03AtanSeries
    q11EdgeS000G020082P03AtanDown_exact q11EdgeS000G020082P03AtanUp_exact q11EdgeS000G020082P03AtanH0_exact q11EdgeS000G020082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P03AtanDown = N3.frac (22227988967) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G020082P03AtanUp = N3.frac (2778498621) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G020082P03AtanH0 = N3.frac (8946277190281683114891258136283609794409867693395793123116242450182930397325491419572253972585251900763474903307131178208693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5304c7354573366c
  have hBridge7 : q11EdgeS000G020082P03AtanP6 = N3.frac (14547959072224777939732579142015584445249772277751915922944415219718343711041431084596868667244294653899575300139273294828961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1cc98e3b5d16726b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (22227988967 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22227988967 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G020082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (22227988967 : Int) * (8946277190281683114891258136283609794409867693395793123116242450182930397325491419572253972585251900763474903307131178208693 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (198857750681305011899993079258061060893075677364731428304842309841163224003479949582105229161946899717086299027292303641644538827490131 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G020082P03AtanDown * q11EdgeS000G020082P03AtanH0) = N3.frac (198857750681305011899993079258061060893075677364731428304842309841163224003479949582105229161946899717086299027292303641644538827490131) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (22227988967 : Int) * (14547959072224777939732579142015584445249772277751915922944415219718343711041431084596868667244294653899575300139273294828961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (323371873749779920188400760099176737191068753749132046698320083658166224856542766228310040378254175860576843297481480360855883260073287 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G020082P03AtanDown * q11EdgeS000G020082P03AtanP6) = N3.frac (323371873749779920188400760099176737191068753749132046698320083658166224856542766228310040378254175860576843297481480360855883260073287) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (323371873749779920188400760099176737191068753749132046698320083658166224856542766228310040378254175860576843297481480360855883260073287 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (323371873749779920188400760099176737191068753749132046698320083658166224856542766228310040378254175860576843297481480360855883260073287 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G020082P03AtanDown * q11EdgeS000G020082P03AtanP6) / (13 : Rat)) = N3.frac (323371873749779920188400760099176737191068753749132046698320083658166224856542766228310040378254175860576843297481480360855883260073287) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((198857750681305011899993079258061060893075677364731428304842309841163224003479949582105229161946899717086299027292303641644538827490131 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (323371873749779920188400760099176737191068753749132046698320083658166224856542766228310040378254175860576843297481480360855883260073287 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3125255499978537180906231048597005102591407692972445837686011263590105786605172365909031749189335198930632803875644412863649069648023190335960491653908887798273 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G020082P03AtanDown * q11EdgeS000G020082P03AtanH0) - ((q11EdgeS000G020082P03AtanDown * q11EdgeS000G020082P03AtanP6) / (13 : Rat))) = N3.frac (3125255499978537180906231048597005102591407692972445837686011263590105786605172365909031749189335198930632803875644412863649069648023190335960491653908887798273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((198857750681305011899993079258061060893075677364731428304842309841163224003479949582105229161946899717086299027292303641644538827490131 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (323371873749779920188400760099176737191068753749132046698320083658166224856542766228310040378254175860576843297481480360855883260073287 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3125255499978537180908472015682091077438313310239933132474745370053587271688791724088782841127591040300594992455465714302362867172074736994861222924901195677183 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G020082P03AtanDown * q11EdgeS000G020082P03AtanH0) + ((q11EdgeS000G020082P03AtanDown * q11EdgeS000G020082P03AtanP6) / (13 : Rat))) = N3.frac (3125255499978537180908472015682091077438313310239933132474745370053587271688791724088782841127591040300594992455465714302362867172074736994861222924901195677183) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2778498621 : Int) * 1099511627776 - (22227988967 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G020082P03AtanUp - q11EdgeS000G020082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3125255499978537180908472015682091077438313310239933132474745370053587271688791724088782841127591040300594992455465714302362867172074736994861222924901195677183 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3125255500119156344357455885744675124654346486482378735811088995544037996935116594063919183485910228713089988296360118414726628500400191059334763736523036655103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G020082P03AtanDown * q11EdgeS000G020082P03AtanH0) + ((q11EdgeS000G020082P03AtanDown * q11EdgeS000G020082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G020082P03AtanUp - q11EdgeS000G020082P03AtanDown)) = N3.frac (3125255500119156344357455885744675124654346486482378735811088995544037996935116594063919183485910228713089988296360118414726628500400191059334763736523036655103) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G020082P03AtanSeries.lo = N3.frac (3125255499978537180906231048597005102591407692972445837686011263590105786605172365909031749189335198930632803875644412863649069648023190335960491653908887798273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e04f6a3a410c65d
  have hBridge52 : q11EdgeS000G020082P03AtanSeries.hi = N3.frac (3125255500119156344357455885744675124654346486482378735811088995544037996935116594063919183485910228713089988296360118414726628500400191059334763736523036655103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a37867afa318ced
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3125255499978537180906231048597005102591407692972445837686011263590105786605172365909031749189335198930632803875644412863649069648023190335960491653908887798273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3125255499978537180906231048597005102591407692972445837686011263590105786605172365909031749189335198930632803875644412863649069648023190335960491653908887798273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G020082P03AtanDown * q11EdgeS000G020082P03AtanH0) - ((q11EdgeS000G020082P03AtanDown * q11EdgeS000G020082P03AtanP6) / (13 : Rat))) = q11EdgeS000G020082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3125255500119156344357455885744675124654346486482378735811088995544037996935116594063919183485910228713089988296360118414726628500400191059334763736523036655103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3125255500119156344357455885744675124654346486482378735811088995544037996935116594063919183485910228713089988296360118414726628500400191059334763736523036655103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G020082P03AtanDown * q11EdgeS000G020082P03AtanH0) + ((q11EdgeS000G020082P03AtanDown * q11EdgeS000G020082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G020082P03AtanUp - q11EdgeS000G020082P03AtanDown)) = q11EdgeS000G020082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_188d99a7c0cfa5f3 : q11EdgeS000G020082P03AtanShifted.lo = N3.frac (3125255499978537180906231048597005102591407692972445837686011263590105786605172365909031749189335198930632803875644412863649069648023190335960491653908887798273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G020082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5488e25b5031c1f4 : q11EdgeS000G020082P03AtanShifted.hi = N3.frac (3125255500119156344357455885744675124654346486482378735811088995544037996935116594063919183485910228713089988296360118414726628500400191059334763736523036655103) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G020082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P03AtanShifted_exact : atanS q11EdgeS000G020082P03AtanReduced = q11EdgeS000G020082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G020082P03AtanReduced q11EdgeS000G020082P03AtanRatio q11EdgeS000G020082P03AtanIndex q11EdgeS000G020082P03AtanSeries q11EdgeS000G020082P03AtanShifted
    q11EdgeS000G020082P03AtanIndex_exact q11EdgeS000G020082P03AtanRatio_exact q11EdgeS000G020082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P03AtanSeries.lo = N3.frac (3125255499978537180906231048597005102591407692972445837686011263590105786605172365909031749189335198930632803875644412863649069648023190335960491653908887798273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e04f6a3a410c65d
  have hBridge5 : q11EdgeS000G020082P03AtanSeries.hi = N3.frac (3125255500119156344357455885744675124654346486482378735811088995544037996935116594063919183485910228713089988296360118414726628500400191059334763736523036655103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a37867afa318ced
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3125255499978537180906231048597005102591407692972445837686011263590105786605172365909031749189335198930632803875644412863649069648023190335960491653908887798273 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3125255499978537180906231048597005102591407692972445837686011263590105786605172365909031749189335198930632803875644412863649069648023190335960491653908887798273 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G020082P03AtanSeries.lo) = N3.frac (3125255499978537180906231048597005102591407692972445837686011263590105786605172365909031749189335198930632803875644412863649069648023190335960491653908887798273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3125255500119156344357455885744675124654346486482378735811088995544037996935116594063919183485910228713089988296360118414726628500400191059334763736523036655103 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3125255500119156344357455885744675124654346486482378735811088995544037996935116594063919183485910228713089988296360118414726628500400191059334763736523036655103 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G020082P03AtanSeries.hi) = N3.frac (3125255500119156344357455885744675124654346486482378735811088995544037996935116594063919183485910228713089988296360118414726628500400191059334763736523036655103) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G020082P03AtanShifted.lo = N3.frac (3125255499978537180906231048597005102591407692972445837686011263590105786605172365909031749189335198930632803875644412863649069648023190335960491653908887798273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_188d99a7c0cfa5f3
  have hBridge17 : q11EdgeS000G020082P03AtanShifted.hi = N3.frac (3125255500119156344357455885744675124654346486482378735811088995544037996935116594063919183485910228713089988296360118414726628500400191059334763736523036655103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5488e25b5031c1f4
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3125255499978537180906231048597005102591407692972445837686011263590105786605172365909031749189335198930632803875644412863649069648023190335960491653908887798273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3125255499978537180906231048597005102591407692972445837686011263590105786605172365909031749189335198930632803875644412863649069648023190335960491653908887798273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G020082P03AtanSeries.lo) = q11EdgeS000G020082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3125255500119156344357455885744675124654346486482378735811088995544037996935116594063919183485910228713089988296360118414726628500400191059334763736523036655103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3125255500119156344357455885744675124654346486482378735811088995544037996935116594063919183485910228713089988296360118414726628500400191059334763736523036655103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G020082P03AtanSeries.hi) = q11EdgeS000G020082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G020082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_034416f1a9024bfe : q11EdgeS000G020082P03AtanPositive.lo = N3.frac (4572665077638679198152082436248420818311272104960107030636335438045246583056042873512140211461404048271405151494577177902761048694584660066159394918936889649331768644915530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G020082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c9bf74b32e07c284 : q11EdgeS000G020082P03AtanPositive.hi = N3.frac (4572665077641361295858386735863310503152262898135737338631270130708273777856331612610735247320262987860945803425475915936503158750869567194475886464732945241070917600469218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G020082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P03AtanPositive_exact : atanP q11EdgeS000G020082P03AtanMagnitude = q11EdgeS000G020082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G020082P03AtanMagnitude q11EdgeS000G020082P03AtanReduced q11EdgeS000G020082P03AtanShifted q11EdgeS000G020082P03AtanPositive
    q11EdgeS000G020082P03AtanReduced_exact q11EdgeS000G020082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P03AtanMagnitude = N3.frac (742170134046571411277) (15003888212500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15003888212500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15003888212499999999 rfl
  have hInt7 : (1 : Int) * 15003888212500000000 < (742170134046571411277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 727166245834071411276 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G020082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G020082P03AtanShifted.lo = N3.frac (3125255499978537180906231048597005102591407692972445837686011263590105786605172365909031749189335198930632803875644412863649069648023190335960491653908887798273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_188d99a7c0cfa5f3
  have hBridge24 : q11EdgeS000G020082P03AtanShifted.hi = N3.frac (3125255500119156344357455885744675124654346486482378735811088995544037996935116594063919183485910228713089988296360118414726628500400191059334763736523036655103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5488e25b5031c1f4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3125255500119156344357455885744675124654346486482378735811088995544037996935116594063919183485910228713089988296360118414726628500400191059334763736523036655103 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4572665077638679198152082436248420818311272104960107030636335438045246583056042873512140211461404048271405151494577177902761048694584660066159394918936889649331768644915530557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G020082P03AtanShifted.hi) = N3.frac (4572665077638679198152082436248420818311272104960107030636335438045246583056042873512140211461404048271405151494577177902761048694584660066159394918936889649331768644915530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3125255499978537180906231048597005102591407692972445837686011263590105786605172365909031749189335198930632803875644412863649069648023190335960491653908887798273 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4572665077641361295858386735863310503152262898135737338631270130708273777856331612610735247320262987860945803425475915936503158750869567194475886464732945241070917600469218499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G020082P03AtanShifted.lo) = N3.frac (4572665077641361295858386735863310503152262898135737338631270130708273777856331612610735247320262987860945803425475915936503158750869567194475886464732945241070917600469218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G020082P03AtanPositive.lo = N3.frac (4572665077638679198152082436248420818311272104960107030636335438045246583056042873512140211461404048271405151494577177902761048694584660066159394918936889649331768644915530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_034416f1a9024bfe
  have hBridge46 : q11EdgeS000G020082P03AtanPositive.hi = N3.frac (4572665077641361295858386735863310503152262898135737338631270130708273777856331612610735247320262987860945803425475915936503158750869567194475886464732945241070917600469218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c9bf74b32e07c284
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4572665077638679198152082436248420818311272104960107030636335438045246583056042873512140211461404048271405151494577177902761048694584660066159394918936889649331768644915530557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4572665077638679198152082436248420818311272104960107030636335438045246583056042873512140211461404048271405151494577177902761048694584660066159394918936889649331768644915530557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G020082P03AtanShifted.hi) = q11EdgeS000G020082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4572665077641361295858386735863310503152262898135737338631270130708273777856331612610735247320262987860945803425475915936503158750869567194475886464732945241070917600469218499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4572665077641361295858386735863310503152262898135737338631270130708273777856331612610735247320262987860945803425475915936503158750869567194475886464732945241070917600469218499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G020082P03AtanShifted.lo) = q11EdgeS000G020082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G020082P03AtanValue_exact : atanI q11EdgeS000G020082P03AtanArgument = q11EdgeS000G020082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G020082P03AtanArgument q11EdgeS000G020082P03AtanMagnitude q11EdgeS000G020082P03AtanPositive q11EdgeS000G020082P03AtanValue
    q11EdgeS000G020082P03AtanMagnitude_exact q11EdgeS000G020082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P03AtanArgument = N3.frac (742170134046571411277) (15003888212500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15003888212500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15003888212499999999 rfl
  have hInt7 : (0 : Int) * 15003888212500000000 ≤ (742170134046571411277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 742170134046571411277 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G020082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G020082P03AtanPositive.lo = N3.frac (4572665077638679198152082436248420818311272104960107030636335438045246583056042873512140211461404048271405151494577177902761048694584660066159394918936889649331768644915530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_034416f1a9024bfe
  have hBridge10 : q11EdgeS000G020082P03AtanPositive.hi = N3.frac (4572665077641361295858386735863310503152262898135737338631270130708273777856331612610735247320262987860945803425475915936503158750869567194475886464732945241070917600469218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c9bf74b32e07c284
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1704883864633 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4572665077638679198152082436248420818311272104960107030636335438045246583056042873512140211461404048271405151494577177902761048694584660066159394918936889649331768644915530557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2929012819034586827433846965070438841714332778989059711688902711380260963827612800791240476239502043062165667949990882301127807422766720526210105732506466240112748749737951232 rfl
  have hInt13 : (4572665077638679198152082436248420818311272104960107030636335438045246583056042873512140211461404048271405151494577177902761048694584660066159394918936889649331768644915530557 : Int) * 1099511627776 < ((1704883864633 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19984779619047383261035632801545234517640040291137357156594482137545973353358505703097549936905012115068145780527985671076018999421430075533564772762372159887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G020082P03AtanPositive.lo) = N3.frac (1704883864633) 1099511627776 := root129_rdn_cert (1704883864633 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1704883864635 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4572665077641361295858386735863310503152262898135737338631270130708273777856331612610735247320262987860945803425475915936503158750869567194475886464732945241070917600469218499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2929012835293869063493931673387873498648992158019733335582720724482968787745444326103985308128186496551640780323461054911681196876829891948029968620536194745878453218101428223 rfl
  have hInt17 : (4572665077641361295858386735863310503152262898135737338631270130708273777856331612610735247320262987860945803425475915936503158750869567194475886464732945241070917600469218499 : Int) * 1099511627776 ≤ (1704883864635 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19984763359765147200950924484110577582980661260463733262776469034838149435526980390352718048220558625593033407057813060522629545358258653713701884732643654121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G020082P03AtanPositive.hi) = N3.frac (1704883864635) 1099511627776 := root129_rup_cert (1704883864635 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G020082P03AtanValue.lo = N3.frac (1704883864633) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G020082P03AtanValue.hi = N3.frac (1704883864635) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1704883864633 : Int) * 1099511627776 = (1704883864633 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G020082P03AtanPositive.lo) = q11EdgeS000G020082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1704883864635 : Int) * 1099511627776 = (1704883864635 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G020082P03AtanPositive.hi) = q11EdgeS000G020082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G020082P03 : EV := ⟨⟨((-383179655577 : Rat) / 549755813888), ((-191589827787 : Rat) / 274877906944)⟩, ⟨((634692032009 : Rat) / 1099511627776), ((1269384064023 : Rat) / 2199023255552)⟩, ⟨((1704883864633 : Rat) / 1099511627776), ((1704883864635 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G020082P03AtU_exact : edge q11EdgeS000G020082P03U q11EdgeS000G020082Y = q11EdgeS000G020082P03 := by
  refine q11Edge082_exact q11EdgeS000G020082P03U q11EdgeS000G020082Y q11EdgeS000G020082P03LogArgument q11EdgeS000G020082P03AtanArgument q11EdgeS000G020082P03LogValue q11EdgeS000G020082P03AtanValue q11EdgeS000G020082P03
    q11EdgeS000G020082P03LogArgument_exact q11EdgeS000G020082P03AtanArgument_exact q11EdgeS000G020082P03LogValue_exact q11EdgeS000G020082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P03U = N3.frac (2226510402139714233831) (1250309078767138501250) := rfl
  have hBridge5 : q11EdgeS000G020082Y = N3.frac (36009331710000000) (1000247263013710801) := rfl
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
  have hInt17 : 0 < (1250309078767138501250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250309078767138501249 rfl
  have hInt18 : (0 : Int) * 1250309078767138501250 ≤ (2226510402139714233831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2226510402139714233831 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G020082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000247263013710801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000247263013710800 rfl
  have hInt22 : (0 : Int) * 1000247263013710801 ≤ (36009331710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36009331710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G020082P03LogValue.lo = N3.frac (634692032009) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G020082P03LogValue.hi = N3.frac (1269384064023) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (634692032009 : Int) * (1099511627776 : Int) = (634692032009 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P03LogValue.lo) = N3.frac (634692032009) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1269384064023 : Int) * (2199023255552 : Int) = (1269384064023 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P03LogValue.hi) = N3.frac (1269384064023) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G020082P03AtanValue.lo = N3.frac (1704883864633) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G020082P03AtanValue.hi = N3.frac (1704883864635) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((634692032009 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-464819595767 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P03LogValue.lo) - (1 : Rat)) = N3.frac (-464819595767) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250309078767138501250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (47404461048909222509207879680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2226510402139714233831 : Int) * (-464819595767 : Int) * (47404461048909222509207879680000 : Int) = (-35687091899779399380214535717013 : Int) * 1250309078767138501250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P03LogValue.lo) - (1 : Rat))) = N3.frac (-35687091899779399380214535717013) (47404461048909222509207879680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8592058565114796579793928192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (36009331710000000 : Int) * (1704883864633 : Int) * (8592058565114796579793928192 : Int) = (479622879754659643847109375 : Int) * 1000247263013710801 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G020082Y * q11EdgeS000G020082P03AtanValue.lo) = N3.frac (479622879754659643847109375) (8592058565114796579793928192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (47404461048909222509207879680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8592058565114796579793928192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1374729370418367452767028510720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-35687091899779399380214535717013 : Int) * 8592058565114796579793928192 + (479622879754659643847109375 : Int) * 47404461048909222509207879680000) * (1374729370418367452767028510720000 : Int) = (-958186004332857039010684035793377 : Int) * 47404461048909222509207879680000 * 8592058565114796579793928192 := rfl
  have hBridge57 : ((q11EdgeS000G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P03AtanValue.lo)) = N3.frac (-958186004332857039010684035793377) (1374729370418367452767028510720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1269384064023 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-929639191529 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P03LogValue.hi) - (1 : Rat)) = N3.frac (-929639191529) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250309078767138501250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2749458740836734905534057021440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2226510402139714233831 : Int) * (-929639191529 : Int) * (2749458740836734905534057021440000 : Int) = (-2069851330176072612041744500417599 : Int) * 1250309078767138501250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P03LogValue.hi) - (1 : Rat))) = N3.frac (-2069851330176072612041744500417599) (2749458740836734905534057021440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8592058565114796579793928192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (36009331710000000 : Int) * (1704883864635 : Int) * (8592058565114796579793928192 : Int) = (479622879755222289655078125 : Int) * 1000247263013710801 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G020082Y * q11EdgeS000G020082P03AtanValue.hi) = N3.frac (479622879755222289655078125) (8592058565114796579793928192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2749458740836734905534057021440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8592058565114796579793928192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2749458740836734905534057021440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2069851330176072612041744500417599 : Int) * 8592058565114796579793928192 + (479622879755222289655078125 : Int) * 2749458740836734905534057021440000) * (2749458740836734905534057021440000 : Int) = (-1916372008654401479352119500417599 : Int) * 2749458740836734905534057021440000 * 8592058565114796579793928192 := rfl
  have hBridge77 : ((q11EdgeS000G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P03AtanValue.hi)) = N3.frac (-1916372008654401479352119500417599) (2749458740836734905534057021440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374729370418367452767028510720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-766359311154 : Int) * 1374729370418367452767028510720000 ≤ (-958186004332857039010684035793377 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 791154008456863868464711700840448 rfl
  have hInt80 : (-958186004332857039010684035793377 : Int) * 1099511627776 < ((-766359311154 : Int)+1) * 1374729370418367452767028510720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 583575361961503584302316809879551 rfl
  have hBridge81 : (rdn ((q11EdgeS000G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P03AtanValue.lo))) = N3.frac (-766359311154) 1099511627776 := root129_rdn_cert (-766359311154 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2749458740836734905534057021440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-766359311148 : Int)-1) * 2749458740836734905534057021440000 < (-1916372008654401479352119500417599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 273348089932161130218935786930175 rfl
  have hInt84 : (-1916372008654401479352119500417599 : Int) * 1099511627776 ≤ (-766359311148 : Int) * 2749458740836734905534057021440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2476110650904573775315121234509824 rfl
  have hBridge85 : (rup ((q11EdgeS000G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P03AtanValue.hi))) = N3.frac (-766359311148) 1099511627776 := root129_rup_cert (-766359311148 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G020082P03.g.lo = N3.frac (-383179655577) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-766359311154 : Int) * 549755813888 = (-383179655577 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P03AtanValue.lo))) = q11EdgeS000G020082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G020082P03.g.hi = N3.frac (-191589827787) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-766359311148 : Int) * 274877906944 = (-191589827787 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P03AtanValue.hi))) = q11EdgeS000G020082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G020082P03.l.lo = N3.frac (634692032009) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (634692032009 : Int) * 1099511627776 = (634692032009 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P03LogValue.lo) = q11EdgeS000G020082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G020082P03.l.hi = N3.frac (1269384064023) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1269384064023 : Int) * 2199023255552 = (1269384064023 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P03LogValue.hi) = q11EdgeS000G020082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G020082P03.a.lo = N3.frac (1704883864633) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1704883864633 : Int) * 1099511627776 = (1704883864633 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G020082P03AtanValue.lo = q11EdgeS000G020082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G020082P03.a.hi = N3.frac (1704883864635) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1704883864635 : Int) * 1099511627776 = (1704883864635 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G020082P03AtanValue.hi = q11EdgeS000G020082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G020082P03_exact : edge (q11EdgeS000G020082X - pinnedEdge 3) q11EdgeS000G020082Y = q11EdgeS000G020082P03 := by
  rw [q11EdgeS000G020082P03U_exact]
  exact q11EdgeS000G020082P03AtU_exact

end Li2Lean.P0.Q11Data
end
