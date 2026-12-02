/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G006.Coordinates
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
def q11EdgeS004G006082P04U : Rat := ((1973684936654081360411 : Rat) / 1357548392963695445000)
def q11EdgeS004G006082P04LogArgument : Rat := ((4600425388601369256256602363429104478088921 : Rat) / 1842937639238312068403657790713748025000000)
def q11EdgeS004G006082P04AtanArgument : Rat := ((1973684936654081360411 : Rat) / 839638707675000000000)
theorem q11EdgeS004G006082P04U_exact : q11EdgeS004G006082X - pinnedEdge 4 = q11EdgeS004G006082P04U := by
  have hBridge1 : q11EdgeS004G006082X = N3.frac (2991846231376852944161) (1357548392963695445000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2991846231376852944161 : Int) * 32 - (24 : Int) * 1357548392963695445000) * (1357548392963695445000 : Int) = (1973684936654081360411 : Int) * 1357548392963695445000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G006082X - pinnedEdge 4) = N3.frac (1973684936654081360411) (1357548392963695445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G006082P04U = N3.frac (1973684936654081360411) (1357548392963695445000) := rfl
  have hInt9 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1973684936654081360411 : Int) * 1357548392963695445000 = (1973684936654081360411 : Int) * 1357548392963695445000 := rfl
  have hBridge12 : (q11EdgeS004G006082X - pinnedEdge 4) = q11EdgeS004G006082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G006082P04LogArgument_exact : q11EdgeS004G006082P04U ^ 2 + q11EdgeS004G006082Y ^ 2 = q11EdgeS004G006082P04LogArgument := by
  have hBridge1 : q11EdgeS004G006082P04U = N3.frac (1973684936654081360411) (1357548392963695445000) := rfl
  have hInt2 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1973684936654081360411 : Int) * (1973684936654081360411 : Int) * (1842937639238312068403657790713748025000000 : Int) = (3895432229175225152350977363429104478088921 : Int) * 1357548392963695445000 * 1357548392963695445000 := rfl
  have hBridge6 : (q11EdgeS004G006082P04U * q11EdgeS004G006082P04U) = N3.frac (3895432229175225152350977363429104478088921) (1842937639238312068403657790713748025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P04U ^ 2) = (q11EdgeS004G006082P04U * q11EdgeS004G006082P04U) := pow_two q11EdgeS004G006082P04U
  have hBridge8 : (q11EdgeS004G006082P04U ^ 2) = N3.frac (3895432229175225152350977363429104478088921) (1842937639238312068403657790713748025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082Y = N3.frac (167927741535000000) (271509678592739089) := rfl
  have hInt10 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (73717505569532482736146311628549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (167927741535000000 : Int) * (167927741535000000 : Int) * (73717505569532482736146311628549921 : Int) = (28199726377045764156225000000000000 : Int) * 271509678592739089 * 271509678592739089 := rfl
  have hBridge14 : (q11EdgeS004G006082Y * q11EdgeS004G006082Y) = N3.frac (28199726377045764156225000000000000) (73717505569532482736146311628549921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G006082Y ^ 2) = (q11EdgeS004G006082Y * q11EdgeS004G006082Y) := pow_two q11EdgeS004G006082Y
  have hBridge16 : (q11EdgeS004G006082Y ^ 2) = N3.frac (28199726377045764156225000000000000) (73717505569532482736146311628549921) := hBridge15.trans hBridge14
  have hInt17 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73717505569532482736146311628549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3895432229175225152350977363429104478088921 : Int) * 73717505569532482736146311628549921 + (28199726377045764156225000000000000 : Int) * 1842937639238312068403657790713748025000000) * (1842937639238312068403657790713748025000000 : Int) = (4600425388601369256256602363429104478088921 : Int) * 1842937639238312068403657790713748025000000 * 73717505569532482736146311628549921 := rfl
  have hBridge21 : ((q11EdgeS004G006082P04U ^ 2) + (q11EdgeS004G006082Y ^ 2)) = N3.frac (4600425388601369256256602363429104478088921) (1842937639238312068403657790713748025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G006082P04LogArgument = N3.frac (4600425388601369256256602363429104478088921) (1842937639238312068403657790713748025000000) := rfl
  have hInt23 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4600425388601369256256602363429104478088921 : Int) * 1842937639238312068403657790713748025000000 = (4600425388601369256256602363429104478088921 : Int) * 1842937639238312068403657790713748025000000 := rfl
  have hBridge26 : ((q11EdgeS004G006082P04U ^ 2) + (q11EdgeS004G006082Y ^ 2)) = q11EdgeS004G006082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G006082P04AtanArgument_exact : q11EdgeS004G006082P04U / q11EdgeS004G006082Y = q11EdgeS004G006082P04AtanArgument := by
  have hBridge1 : q11EdgeS004G006082P04U = N3.frac (1973684936654081360411) (1357548392963695445000) := rfl
  have hBridge2 : q11EdgeS004G006082Y = N3.frac (167927741535000000) (271509678592739089) := rfl
  have hInt3 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (167927741535000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1973684936654081360411 : Int) * 271509678592739089 * (839638707675000000000 : Int) = (1973684936654081360411 : Int) * 1357548392963695445000 * (167927741535000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G006082P04U / q11EdgeS004G006082Y) = N3.frac (1973684936654081360411) (839638707675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G006082P04AtanArgument = N3.frac (1973684936654081360411) (839638707675000000000) := rfl
  have hInt10 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1973684936654081360411 : Int) * 839638707675000000000 = (1973684936654081360411 : Int) * 839638707675000000000 := rfl
  have hBridge13 : (q11EdgeS004G006082P04U / q11EdgeS004G006082Y) = q11EdgeS004G006082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G006082P04LogK : Int := 1
def q11EdgeS004G006082P04LogDown : Rat := ((1372325655461 : Rat) / 1099511627776)
def q11EdgeS004G006082P04LogUp : Rat := ((686162827731 : Rat) / 549755813888)
def q11EdgeS004G006082P04LogY : Rat := ((272814027685 : Rat) / 2471837283237)
theorem q11EdgeS004G006082P04LogK_exact : logRed q11EdgeS004G006082P04LogArgument = q11EdgeS004G006082P04LogK := by
  have hBridge1 : q11EdgeS004G006082P04LogArgument = N3.frac (4600425388601369256256602363429104478088921) (1842937639238312068403657790713748025000000) := rfl
  have hInt2 : (1842937639238312068403657790713748025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (345028353091387908382075558668054040149481 : Int) * 4600425388601369256256602363429104478088921 + (-861275586082750950629520320469122109624162 : Int) * 1842937639238312068403657790713748025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G006082P04LogArgument.num = (4600425388601369256256602363429104478088921 : Int) ∧ q11EdgeS004G006082P04LogArgument.den = (1842937639238312068403657790713748025000000 : Nat) := N3.canonical hInt2 (345028353091387908382075558668054040149481) (-861275586082750950629520320469122109624162) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4600425388601369256256602363429104478088921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4600425388601369256256602363429104478088921 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4600425388601369256256602363429104478088921 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1842937639238312068403657790713748025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1842937639238312068403657790713748025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1842937639238312068403657790713748025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3685875278476624136807315581427496050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4600425388601369256256602363429104478088921 : Int) * 1 * (3685875278476624136807315581427496050000000 : Int) = (4600425388601369256256602363429104478088921 : Int) * 1842937639238312068403657790713748025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G006082P04LogArgument / pow2z (1 : Int)) = N3.frac (4600425388601369256256602363429104478088921) (3685875278476624136807315581427496050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3685875278476624136807315581427496050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3685875278476624136807315581427496049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (4600425388601369256256602363429104478088921 : Int) * 3 ≤ (4 : Int) * 3685875278476624136807315581427496050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 942224948102388778459455235422670765733237 rfl
  have hBridge42 : (q11EdgeS004G006082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3685875278476624136807315581427496050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3685875278476624136807315581427496049999999 rfl
  have hInt45 : (2 : Int) * 3685875278476624136807315581427496050000000 ≤ (4600425388601369256256602363429104478088921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6429525608850859495155175927432321334266763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G006082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G006082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G006082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4600425388601369256256602363429104478088921 : Int) - (Nat.log2 1842937639238312068403657790713748025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G006082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G006082P04LogDown_exact : rdn (q11EdgeS004G006082P04LogArgument / pow2z q11EdgeS004G006082P04LogK) = q11EdgeS004G006082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G006082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G006082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G006082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P04LogArgument = N3.frac (4600425388601369256256602363429104478088921) (1842937639238312068403657790713748025000000) := rfl
  have hInt10 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3685875278476624136807315581427496050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4600425388601369256256602363429104478088921 : Int) * 1 * (3685875278476624136807315581427496050000000 : Int) = (4600425388601369256256602363429104478088921 : Int) * 1842937639238312068403657790713748025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P04LogArgument / pow2z q11EdgeS004G006082P04LogK) = N3.frac (4600425388601369256256602363429104478088921) (3685875278476624136807315581427496050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3685875278476624136807315581427496050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1372325655461 : Int) * 3685875278476624136807315581427496050000000 ≤ (4600425388601369256256602363429104478088921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199742818506645818736563013282025331469696 rfl
  have hInt18 : (4600425388601369256256602363429104478088921 : Int) * 1099511627776 < ((1372325655461 : Int)+1) * 3685875278476624136807315581427496050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3486132459969978318070752568145470718530303 rfl
  have hBridge19 : (rdn (q11EdgeS004G006082P04LogArgument / pow2z q11EdgeS004G006082P04LogK)) = N3.frac (1372325655461) 1099511627776 := root129_rdn_cert (1372325655461 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G006082P04LogDown = N3.frac (1372325655461) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1372325655461 : Int) * 1099511627776 = (1372325655461 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G006082P04LogArgument / pow2z q11EdgeS004G006082P04LogK)) = q11EdgeS004G006082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G006082P04LogUp_exact : rup (q11EdgeS004G006082P04LogArgument / pow2z q11EdgeS004G006082P04LogK) = q11EdgeS004G006082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G006082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G006082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G006082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P04LogArgument = N3.frac (4600425388601369256256602363429104478088921) (1842937639238312068403657790713748025000000) := rfl
  have hInt10 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3685875278476624136807315581427496050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4600425388601369256256602363429104478088921 : Int) * 1 * (3685875278476624136807315581427496050000000 : Int) = (4600425388601369256256602363429104478088921 : Int) * 1842937639238312068403657790713748025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P04LogArgument / pow2z q11EdgeS004G006082P04LogK) = N3.frac (4600425388601369256256602363429104478088921) (3685875278476624136807315581427496050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3685875278476624136807315581427496050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1372325655462 : Int)-1) * 3685875278476624136807315581427496050000000 < (4600425388601369256256602363429104478088921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199742818506645818736563013282025331469695 rfl
  have hInt18 : (4600425388601369256256602363429104478088921 : Int) * 1099511627776 ≤ (1372325655462 : Int) * 3685875278476624136807315581427496050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3486132459969978318070752568145470718530304 rfl
  have hBridge19 : (rup (q11EdgeS004G006082P04LogArgument / pow2z q11EdgeS004G006082P04LogK)) = N3.frac (1372325655462) 1099511627776 := root129_rup_cert (1372325655462 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G006082P04LogUp = N3.frac (686162827731) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1372325655462 : Int) * 549755813888 = (686162827731 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G006082P04LogArgument / pow2z q11EdgeS004G006082P04LogK)) = q11EdgeS004G006082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G006082P04LogY_exact : logCoordinate q11EdgeS004G006082P04LogDown = q11EdgeS004G006082P04LogY := by
  have hBridge1 : q11EdgeS004G006082P04LogDown = N3.frac (1372325655461) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1372325655461 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (272814027685 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G006082P04LogDown - (1 : Rat)) = N3.frac (272814027685) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1372325655461 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2471837283237 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G006082P04LogDown + (1 : Rat)) = N3.frac (2471837283237) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2471837283237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2471837283237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (272814027685 : Int) * 1099511627776 * (2471837283237 : Int) = (272814027685 : Int) * 1099511627776 * (2471837283237 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G006082P04LogDown - (1 : Rat)) / (q11EdgeS004G006082P04LogDown + (1 : Rat))) = N3.frac (272814027685) (2471837283237) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G006082P04LogDown = ((q11EdgeS004G006082P04LogDown - (1 : Rat)) / (q11EdgeS004G006082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G006082P04LogDown = N3.frac (272814027685) (2471837283237) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G006082P04LogY = N3.frac (272814027685) (2471837283237) := rfl
  have hInt23 : (2471837283237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2471837283237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (272814027685 : Int) * 2471837283237 = (272814027685 : Int) * 2471837283237 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G006082P04LogDown = q11EdgeS004G006082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G006082P04LogH0 : Rat := ((31350395044529817079668638514219156652400582967140036701688823433487738762489290369520914835420154613311876473885368870365388 : Rat) / 31222682694311068494156262580133017198165892445170662565614144167416974340700744022606538998402796999963090662897402136700113)
def q11EdgeS004G006082P04LogH1 : Rat := ((1715929744061917883212964798474872089926721514940510611167660896170448420924347978925614515127010419 : Rat) / 5110112466707046796751947532581964482557060070652593957904452758903836717102769413396232030397681977)
def q11EdgeS004G006082P04LogH2 : Rat := ((843701782876691384074832369658799060310620933559197196618065317550303767008 : Rat) / 4181775422384308002929537577662136782495815653455098825235855718070619448165)
def q11EdgeS004G006082P04LogH3 : Rat := ((19741893847114183189471122630034869179058310943851 : Rat) / 136883450586959214488320860362302930369338992826057)
def q11EdgeS004G006082P04LogH4 : Rat := ((2514060094300763336715292 : Rat) / 22403258367601734191059953)
def q11EdgeS004G006082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G006082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G006082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G006082P04LogP1 : Rat := ((74427493701711946459225 : Rat) / 6109979554800472961198169)
def q11EdgeS004G006082P04LogP2 : Rat := ((5539451818718371458620342749444253014587600625 : Rat) / 37331850160079785769542052826082617373456088952561)
def q11EdgeS004G006082P04LogP3 : Rat := ((412287515348598378737827773272146214117891643900151837663557147015625 : Rat) / 228096841220962254705247504236116551772499035643005390467410311894761060809)
def q11EdgeS004G006082P04LogP4 : Rat := ((30685526451902273289423596382944490517759348187236807633244901787023407143714341994500390625 : Rat) / 1393667036374649126386894781613263040697380019268889261246668934246500922846209840017154190108458721)
def q11EdgeS004G006082P04LogP5 : Rat := ((2283846826732671776623042170446500874929190963043273623641230813475129438952911780307200596382062230653348134765625 : Rat) / 8515277098448473225678980703672641054045243394137453426985675682022811183827475642529056090473490090899024726244746037281849)
def q11EdgeS004G006082P04LogP6 : Rat := ((169980995312320743727216527939355177227080594458126073492709677540611511767202090386083954565662882608708094965245910261765769843994140625 : Rat) / 52028168974980865605833001683211279959387726615421264517219699491906027820735230141378618773930716712295381577354988020167334227446559138046995734481)
theorem q11EdgeS004G006082P04LogH6_exact : hsum (q11EdgeS004G006082P04LogY ^ 2) 6 0 = q11EdgeS004G006082P04LogH6 := by
  have hBridge1 : q11EdgeS004G006082P04LogY = N3.frac (272814027685) (2471837283237) := rfl
  have hInt2 : (2471837283237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2471837283237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6109979554800472961198169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (272814027685 : Int) * (272814027685 : Int) * (6109979554800472961198169 : Int) = (74427493701711946459225 : Int) * 2471837283237 * 2471837283237 := rfl
  have hBridge6 : (q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogY) = N3.frac (74427493701711946459225) (6109979554800472961198169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P04LogY ^ 2) = (q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogY) := pow_two q11EdgeS004G006082P04LogY
  have hBridge8 : (q11EdgeS004G006082P04LogY ^ 2) = N3.frac (74427493701711946459225) (6109979554800472961198169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G006082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G006082P04LogH5_exact : hsum (q11EdgeS004G006082P04LogY ^ 2) 5 1 = q11EdgeS004G006082P04LogH5 := by
  have hBridge1 : q11EdgeS004G006082P04LogY = N3.frac (272814027685) (2471837283237) := rfl
  have hInt2 : (2471837283237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2471837283237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6109979554800472961198169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (272814027685 : Int) * (272814027685 : Int) * (6109979554800472961198169 : Int) = (74427493701711946459225 : Int) * 2471837283237 * 2471837283237 := rfl
  have hBridge6 : (q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogY) = N3.frac (74427493701711946459225) (6109979554800472961198169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P04LogY ^ 2) = (q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogY) := pow_two q11EdgeS004G006082P04LogY
  have hBridge8 : (q11EdgeS004G006082P04LogY ^ 2) = N3.frac (74427493701711946459225) (6109979554800472961198169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6109979554800472961198169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74427493701711946459225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6109979554800472961198169 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G006082P04LogY ^ 2) * q11EdgeS004G006082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G006082P04LogY ^ 2) * q11EdgeS004G006082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G006082P04LogY ^ 2) * q11EdgeS004G006082P04LogH6)) = q11EdgeS004G006082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P04LogY ^ 2) 5 0 q11EdgeS004G006082P04LogH6 q11EdgeS004G006082P04LogH5 q11EdgeS004G006082P04LogH6_exact hBridge32
theorem q11EdgeS004G006082P04LogH4_exact : hsum (q11EdgeS004G006082P04LogY ^ 2) 4 2 = q11EdgeS004G006082P04LogH4 := by
  have hBridge1 : q11EdgeS004G006082P04LogY = N3.frac (272814027685) (2471837283237) := rfl
  have hInt2 : (2471837283237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2471837283237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6109979554800472961198169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (272814027685 : Int) * (272814027685 : Int) * (6109979554800472961198169 : Int) = (74427493701711946459225 : Int) * 2471837283237 * 2471837283237 := rfl
  have hBridge6 : (q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogY) = N3.frac (74427493701711946459225) (6109979554800472961198169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P04LogY ^ 2) = (q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogY) := pow_two q11EdgeS004G006082P04LogY
  have hBridge8 : (q11EdgeS004G006082P04LogY ^ 2) = N3.frac (74427493701711946459225) (6109979554800472961198169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P04LogH4 = N3.frac (2514060094300763336715292) (22403258367601734191059953) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6109979554800472961198169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67209775102805202573179859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74427493701711946459225 : Int) * (1 : Int) * (67209775102805202573179859 : Int) = (74427493701711946459225 : Int) * 6109979554800472961198169 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G006082P04LogY ^ 2) * q11EdgeS004G006082P04LogH5) = N3.frac (74427493701711946459225) (67209775102805202573179859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67209775102805202573179859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22403258367601734191059953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67209775102805202573179859 + (74427493701711946459225 : Int) * 9) * (22403258367601734191059953 : Int) = (2514060094300763336715292 : Int) * 9 * 67209775102805202573179859 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G006082P04LogY ^ 2) * q11EdgeS004G006082P04LogH5)) = N3.frac (2514060094300763336715292) (22403258367601734191059953) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22403258367601734191059953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22403258367601734191059953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2514060094300763336715292 : Int) * 22403258367601734191059953 = (2514060094300763336715292 : Int) * 22403258367601734191059953 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G006082P04LogY ^ 2) * q11EdgeS004G006082P04LogH5)) = q11EdgeS004G006082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P04LogY ^ 2) 4 1 q11EdgeS004G006082P04LogH5 q11EdgeS004G006082P04LogH4 q11EdgeS004G006082P04LogH5_exact hBridge32
theorem q11EdgeS004G006082P04LogH3_exact : hsum (q11EdgeS004G006082P04LogY ^ 2) 3 3 = q11EdgeS004G006082P04LogH3 := by
  have hBridge1 : q11EdgeS004G006082P04LogY = N3.frac (272814027685) (2471837283237) := rfl
  have hInt2 : (2471837283237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2471837283237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6109979554800472961198169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (272814027685 : Int) * (272814027685 : Int) * (6109979554800472961198169 : Int) = (74427493701711946459225 : Int) * 2471837283237 * 2471837283237 := rfl
  have hBridge6 : (q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogY) = N3.frac (74427493701711946459225) (6109979554800472961198169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P04LogY ^ 2) = (q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogY) := pow_two q11EdgeS004G006082P04LogY
  have hBridge8 : (q11EdgeS004G006082P04LogY ^ 2) = N3.frac (74427493701711946459225) (6109979554800472961198169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P04LogH3 = N3.frac (19741893847114183189471122630034869179058310943851) (136883450586959214488320860362302930369338992826057) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P04LogH4 = N3.frac (2514060094300763336715292) (22403258367601734191059953) := rfl
  have hInt19 : (6109979554800472961198169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22403258367601734191059953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (136883450586959214488320860362302930369338992826057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74427493701711946459225 : Int) * (2514060094300763336715292 : Int) * (136883450586959214488320860362302930369338992826057 : Int) = (187115191834295405425285435420164840581311968700 : Int) * 6109979554800472961198169 * 22403258367601734191059953 := rfl
  have hBridge23 : ((q11EdgeS004G006082P04LogY ^ 2) * q11EdgeS004G006082P04LogH4) = N3.frac (187115191834295405425285435420164840581311968700) (136883450586959214488320860362302930369338992826057) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (136883450586959214488320860362302930369338992826057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (136883450586959214488320860362302930369338992826057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 136883450586959214488320860362302930369338992826057 + (187115191834295405425285435420164840581311968700 : Int) * 7) * (136883450586959214488320860362302930369338992826057 : Int) = (19741893847114183189471122630034869179058310943851 : Int) * 7 * 136883450586959214488320860362302930369338992826057 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G006082P04LogY ^ 2) * q11EdgeS004G006082P04LogH4)) = N3.frac (19741893847114183189471122630034869179058310943851) (136883450586959214488320860362302930369338992826057) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (136883450586959214488320860362302930369338992826057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (136883450586959214488320860362302930369338992826057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19741893847114183189471122630034869179058310943851 : Int) * 136883450586959214488320860362302930369338992826057 = (19741893847114183189471122630034869179058310943851 : Int) * 136883450586959214488320860362302930369338992826057 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G006082P04LogY ^ 2) * q11EdgeS004G006082P04LogH4)) = q11EdgeS004G006082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P04LogY ^ 2) 3 2 q11EdgeS004G006082P04LogH4 q11EdgeS004G006082P04LogH3 q11EdgeS004G006082P04LogH4_exact hBridge32
theorem q11EdgeS004G006082P04LogH2_exact : hsum (q11EdgeS004G006082P04LogY ^ 2) 2 4 = q11EdgeS004G006082P04LogH2 := by
  have hBridge1 : q11EdgeS004G006082P04LogY = N3.frac (272814027685) (2471837283237) := rfl
  have hInt2 : (2471837283237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2471837283237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6109979554800472961198169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (272814027685 : Int) * (272814027685 : Int) * (6109979554800472961198169 : Int) = (74427493701711946459225 : Int) * 2471837283237 * 2471837283237 := rfl
  have hBridge6 : (q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogY) = N3.frac (74427493701711946459225) (6109979554800472961198169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P04LogY ^ 2) = (q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogY) := pow_two q11EdgeS004G006082P04LogY
  have hBridge8 : (q11EdgeS004G006082P04LogY ^ 2) = N3.frac (74427493701711946459225) (6109979554800472961198169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P04LogH2 = N3.frac (843701782876691384074832369658799060310620933559197196618065317550303767008) (4181775422384308002929537577662136782495815653455098825235855718070619448165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P04LogH3 = N3.frac (19741893847114183189471122630034869179058310943851) (136883450586959214488320860362302930369338992826057) := rfl
  have hInt19 : (6109979554800472961198169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (136883450586959214488320860362302930369338992826057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (836355084476861600585907515532427356499163130691019765047171143614123889633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74427493701711946459225 : Int) * (19741893847114183189471122630034869179058310943851 : Int) * (836355084476861600585907515532427356499163130691019765047171143614123889633 : Int) = (1469339679965956697784970825274340762291560573635486314178834787235975475 : Int) * 6109979554800472961198169 * 136883450586959214488320860362302930369338992826057 := rfl
  have hBridge23 : ((q11EdgeS004G006082P04LogY ^ 2) * q11EdgeS004G006082P04LogH3) = N3.frac (1469339679965956697784970825274340762291560573635486314178834787235975475) (836355084476861600585907515532427356499163130691019765047171143614123889633) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (836355084476861600585907515532427356499163130691019765047171143614123889633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4181775422384308002929537577662136782495815653455098825235855718070619448165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 836355084476861600585907515532427356499163130691019765047171143614123889633 + (1469339679965956697784970825274340762291560573635486314178834787235975475 : Int) * 5) * (4181775422384308002929537577662136782495815653455098825235855718070619448165 : Int) = (843701782876691384074832369658799060310620933559197196618065317550303767008 : Int) * 5 * 836355084476861600585907515532427356499163130691019765047171143614123889633 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G006082P04LogY ^ 2) * q11EdgeS004G006082P04LogH3)) = N3.frac (843701782876691384074832369658799060310620933559197196618065317550303767008) (4181775422384308002929537577662136782495815653455098825235855718070619448165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4181775422384308002929537577662136782495815653455098825235855718070619448165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4181775422384308002929537577662136782495815653455098825235855718070619448165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (843701782876691384074832369658799060310620933559197196618065317550303767008 : Int) * 4181775422384308002929537577662136782495815653455098825235855718070619448165 = (843701782876691384074832369658799060310620933559197196618065317550303767008 : Int) * 4181775422384308002929537577662136782495815653455098825235855718070619448165 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G006082P04LogY ^ 2) * q11EdgeS004G006082P04LogH3)) = q11EdgeS004G006082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P04LogY ^ 2) 2 3 q11EdgeS004G006082P04LogH3 q11EdgeS004G006082P04LogH2 q11EdgeS004G006082P04LogH3_exact hBridge32
theorem q11EdgeS004G006082P04LogH1_exact : hsum (q11EdgeS004G006082P04LogY ^ 2) 1 5 = q11EdgeS004G006082P04LogH1 := by
  have hBridge1 : q11EdgeS004G006082P04LogY = N3.frac (272814027685) (2471837283237) := rfl
  have hInt2 : (2471837283237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2471837283237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6109979554800472961198169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (272814027685 : Int) * (272814027685 : Int) * (6109979554800472961198169 : Int) = (74427493701711946459225 : Int) * 2471837283237 * 2471837283237 := rfl
  have hBridge6 : (q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogY) = N3.frac (74427493701711946459225) (6109979554800472961198169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P04LogY ^ 2) = (q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogY) := pow_two q11EdgeS004G006082P04LogY
  have hBridge8 : (q11EdgeS004G006082P04LogY ^ 2) = N3.frac (74427493701711946459225) (6109979554800472961198169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P04LogH1 = N3.frac (1715929744061917883212964798474872089926721514940510611167660896170448420924347978925614515127010419) (5110112466707046796751947532581964482557060070652593957904452758903836717102769413396232030397681977) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P04LogH2 = N3.frac (843701782876691384074832369658799060310620933559197196618065317550303767008) (4181775422384308002929537577662136782495815653455098825235855718070619448165) := rfl
  have hInt19 : (6109979554800472961198169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4181775422384308002929537577662136782495815653455098825235855718070619448165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5110112466707046796751947532581964482557060070652593957904452758903836717102769413396232030397681977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74427493701711946459225 : Int) * (843701782876691384074832369658799060310620933559197196618065317550303767008 : Int) * (5110112466707046796751947532581964482557060070652593957904452758903836717102769413396232030397681977 : Int) = (12558921826235617628982287614217262407701491389645958532843309869169515223424841126870504994449760 : Int) * 6109979554800472961198169 * 4181775422384308002929537577662136782495815653455098825235855718070619448165 := rfl
  have hBridge23 : ((q11EdgeS004G006082P04LogY ^ 2) * q11EdgeS004G006082P04LogH2) = N3.frac (12558921826235617628982287614217262407701491389645958532843309869169515223424841126870504994449760) (5110112466707046796751947532581964482557060070652593957904452758903836717102769413396232030397681977) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5110112466707046796751947532581964482557060070652593957904452758903836717102769413396232030397681977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5110112466707046796751947532581964482557060070652593957904452758903836717102769413396232030397681977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5110112466707046796751947532581964482557060070652593957904452758903836717102769413396232030397681977 + (12558921826235617628982287614217262407701491389645958532843309869169515223424841126870504994449760 : Int) * 3) * (5110112466707046796751947532581964482557060070652593957904452758903836717102769413396232030397681977 : Int) = (1715929744061917883212964798474872089926721514940510611167660896170448420924347978925614515127010419 : Int) * 3 * 5110112466707046796751947532581964482557060070652593957904452758903836717102769413396232030397681977 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G006082P04LogY ^ 2) * q11EdgeS004G006082P04LogH2)) = N3.frac (1715929744061917883212964798474872089926721514940510611167660896170448420924347978925614515127010419) (5110112466707046796751947532581964482557060070652593957904452758903836717102769413396232030397681977) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5110112466707046796751947532581964482557060070652593957904452758903836717102769413396232030397681977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5110112466707046796751947532581964482557060070652593957904452758903836717102769413396232030397681977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1715929744061917883212964798474872089926721514940510611167660896170448420924347978925614515127010419 : Int) * 5110112466707046796751947532581964482557060070652593957904452758903836717102769413396232030397681977 = (1715929744061917883212964798474872089926721514940510611167660896170448420924347978925614515127010419 : Int) * 5110112466707046796751947532581964482557060070652593957904452758903836717102769413396232030397681977 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G006082P04LogY ^ 2) * q11EdgeS004G006082P04LogH2)) = q11EdgeS004G006082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P04LogY ^ 2) 1 4 q11EdgeS004G006082P04LogH2 q11EdgeS004G006082P04LogH1 q11EdgeS004G006082P04LogH2_exact hBridge32
theorem q11EdgeS004G006082P04LogH0_exact : hsum (q11EdgeS004G006082P04LogY ^ 2) 0 6 = q11EdgeS004G006082P04LogH0 := by
  have hBridge1 : q11EdgeS004G006082P04LogY = N3.frac (272814027685) (2471837283237) := rfl
  have hInt2 : (2471837283237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2471837283237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6109979554800472961198169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (272814027685 : Int) * (272814027685 : Int) * (6109979554800472961198169 : Int) = (74427493701711946459225 : Int) * 2471837283237 * 2471837283237 := rfl
  have hBridge6 : (q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogY) = N3.frac (74427493701711946459225) (6109979554800472961198169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P04LogY ^ 2) = (q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogY) := pow_two q11EdgeS004G006082P04LogY
  have hBridge8 : (q11EdgeS004G006082P04LogY ^ 2) = N3.frac (74427493701711946459225) (6109979554800472961198169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P04LogH0 = N3.frac (31350395044529817079668638514219156652400582967140036701688823433487738762489290369520914835420154613311876473885368870365388) (31222682694311068494156262580133017198165892445170662565614144167416974340700744022606538998402796999963090662897402136700113) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P04LogH1 = N3.frac (1715929744061917883212964798474872089926721514940510611167660896170448420924347978925614515127010419) (5110112466707046796751947532581964482557060070652593957904452758903836717102769413396232030397681977) := rfl
  have hInt19 : (6109979554800472961198169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5110112466707046796751947532581964482557060070652593957904452758903836717102769413396232030397681977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31222682694311068494156262580133017198165892445170662565614144167416974340700744022606538998402796999963090662897402136700113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74427493701711946459225 : Int) * (1715929744061917883212964798474872089926721514940510611167660896170448420924347978925614515127010419 : Int) * (31222682694311068494156262580133017198165892445170662565614144167416974340700744022606538998402796999963090662897402136700113 : Int) = (127712350218748585512375934086139454234690521969374136074679266070764421788546346914375837017357613348785810987966733665275 : Int) * 6109979554800472961198169 * 5110112466707046796751947532581964482557060070652593957904452758903836717102769413396232030397681977 := rfl
  have hBridge23 : ((q11EdgeS004G006082P04LogY ^ 2) * q11EdgeS004G006082P04LogH1) = N3.frac (127712350218748585512375934086139454234690521969374136074679266070764421788546346914375837017357613348785810987966733665275) (31222682694311068494156262580133017198165892445170662565614144167416974340700744022606538998402796999963090662897402136700113) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31222682694311068494156262580133017198165892445170662565614144167416974340700744022606538998402796999963090662897402136700113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31222682694311068494156262580133017198165892445170662565614144167416974340700744022606538998402796999963090662897402136700113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31222682694311068494156262580133017198165892445170662565614144167416974340700744022606538998402796999963090662897402136700113 + (127712350218748585512375934086139454234690521969374136074679266070764421788546346914375837017357613348785810987966733665275 : Int) * 1) * (31222682694311068494156262580133017198165892445170662565614144167416974340700744022606538998402796999963090662897402136700113 : Int) = (31350395044529817079668638514219156652400582967140036701688823433487738762489290369520914835420154613311876473885368870365388 : Int) * 1 * 31222682694311068494156262580133017198165892445170662565614144167416974340700744022606538998402796999963090662897402136700113 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G006082P04LogY ^ 2) * q11EdgeS004G006082P04LogH1)) = N3.frac (31350395044529817079668638514219156652400582967140036701688823433487738762489290369520914835420154613311876473885368870365388) (31222682694311068494156262580133017198165892445170662565614144167416974340700744022606538998402796999963090662897402136700113) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31222682694311068494156262580133017198165892445170662565614144167416974340700744022606538998402796999963090662897402136700113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31222682694311068494156262580133017198165892445170662565614144167416974340700744022606538998402796999963090662897402136700113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31350395044529817079668638514219156652400582967140036701688823433487738762489290369520914835420154613311876473885368870365388 : Int) * 31222682694311068494156262580133017198165892445170662565614144167416974340700744022606538998402796999963090662897402136700113 = (31350395044529817079668638514219156652400582967140036701688823433487738762489290369520914835420154613311876473885368870365388 : Int) * 31222682694311068494156262580133017198165892445170662565614144167416974340700744022606538998402796999963090662897402136700113 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G006082P04LogY ^ 2) * q11EdgeS004G006082P04LogH1)) = q11EdgeS004G006082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P04LogY ^ 2) 0 5 q11EdgeS004G006082P04LogH1 q11EdgeS004G006082P04LogH0 q11EdgeS004G006082P04LogH1_exact hBridge32
theorem q11EdgeS004G006082P04LogP0_exact : (q11EdgeS004G006082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G006082P04LogP0 := by
  have hBridge1 : q11EdgeS004G006082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G006082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G006082P04LogP1_exact : (q11EdgeS004G006082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G006082P04LogP1 := by
  have hBridge1 : q11EdgeS004G006082P04LogP1 = N3.frac (74427493701711946459225) (6109979554800472961198169) := rfl
  have hBridge2 : q11EdgeS004G006082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G006082P04LogY = N3.frac (272814027685) (2471837283237) := rfl
  have hInt4 : (2471837283237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2471837283237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6109979554800472961198169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (272814027685 : Int) * (272814027685 : Int) * (6109979554800472961198169 : Int) = (74427493701711946459225 : Int) * 2471837283237 * 2471837283237 := rfl
  have hBridge8 : (q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogY) = N3.frac (74427493701711946459225) (6109979554800472961198169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P04LogY ^ 2) = (q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogY) := pow_two q11EdgeS004G006082P04LogY
  have hBridge10 : (q11EdgeS004G006082P04LogY ^ 2) = N3.frac (74427493701711946459225) (6109979554800472961198169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6109979554800472961198169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6109979554800472961198169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (74427493701711946459225 : Int) * (6109979554800472961198169 : Int) = (74427493701711946459225 : Int) * 1 * 6109979554800472961198169 := rfl
  have hBridge15 : (q11EdgeS004G006082P04LogP0 * (q11EdgeS004G006082P04LogY ^ 2)) = N3.frac (74427493701711946459225) (6109979554800472961198169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6109979554800472961198169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6109979554800472961198169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74427493701711946459225 : Int) * 6109979554800472961198169 = (74427493701711946459225 : Int) * 6109979554800472961198169 := rfl
  have hBridge19 : (q11EdgeS004G006082P04LogP0 * (q11EdgeS004G006082P04LogY ^ 2)) = q11EdgeS004G006082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P04LogY ^ 2) 0 q11EdgeS004G006082P04LogP0 q11EdgeS004G006082P04LogP1 q11EdgeS004G006082P04LogP0_exact hBridge19
theorem q11EdgeS004G006082P04LogP2_exact : (q11EdgeS004G006082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G006082P04LogP2 := by
  have hBridge1 : q11EdgeS004G006082P04LogP2 = N3.frac (5539451818718371458620342749444253014587600625) (37331850160079785769542052826082617373456088952561) := rfl
  have hBridge2 : q11EdgeS004G006082P04LogP1 = N3.frac (74427493701711946459225) (6109979554800472961198169) := rfl
  have hBridge3 : q11EdgeS004G006082P04LogY = N3.frac (272814027685) (2471837283237) := rfl
  have hInt4 : (2471837283237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2471837283237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6109979554800472961198169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (272814027685 : Int) * (272814027685 : Int) * (6109979554800472961198169 : Int) = (74427493701711946459225 : Int) * 2471837283237 * 2471837283237 := rfl
  have hBridge8 : (q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogY) = N3.frac (74427493701711946459225) (6109979554800472961198169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P04LogY ^ 2) = (q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogY) := pow_two q11EdgeS004G006082P04LogY
  have hBridge10 : (q11EdgeS004G006082P04LogY ^ 2) = N3.frac (74427493701711946459225) (6109979554800472961198169) := hBridge9.trans hBridge8
  have hInt11 : (6109979554800472961198169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6109979554800472961198169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37331850160079785769542052826082617373456088952561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74427493701711946459225 : Int) * (74427493701711946459225 : Int) * (37331850160079785769542052826082617373456088952561 : Int) = (5539451818718371458620342749444253014587600625 : Int) * 6109979554800472961198169 * 6109979554800472961198169 := rfl
  have hBridge15 : (q11EdgeS004G006082P04LogP1 * (q11EdgeS004G006082P04LogY ^ 2)) = N3.frac (5539451818718371458620342749444253014587600625) (37331850160079785769542052826082617373456088952561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37331850160079785769542052826082617373456088952561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37331850160079785769542052826082617373456088952561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5539451818718371458620342749444253014587600625 : Int) * 37331850160079785769542052826082617373456088952561 = (5539451818718371458620342749444253014587600625 : Int) * 37331850160079785769542052826082617373456088952561 := rfl
  have hBridge19 : (q11EdgeS004G006082P04LogP1 * (q11EdgeS004G006082P04LogY ^ 2)) = q11EdgeS004G006082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P04LogY ^ 2) 1 q11EdgeS004G006082P04LogP1 q11EdgeS004G006082P04LogP2 q11EdgeS004G006082P04LogP1_exact hBridge19
theorem q11EdgeS004G006082P04LogP3_exact : (q11EdgeS004G006082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G006082P04LogP3 := by
  have hBridge1 : q11EdgeS004G006082P04LogP3 = N3.frac (412287515348598378737827773272146214117891643900151837663557147015625) (228096841220962254705247504236116551772499035643005390467410311894761060809) := rfl
  have hBridge2 : q11EdgeS004G006082P04LogP2 = N3.frac (5539451818718371458620342749444253014587600625) (37331850160079785769542052826082617373456088952561) := rfl
  have hBridge3 : q11EdgeS004G006082P04LogY = N3.frac (272814027685) (2471837283237) := rfl
  have hInt4 : (2471837283237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2471837283237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6109979554800472961198169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (272814027685 : Int) * (272814027685 : Int) * (6109979554800472961198169 : Int) = (74427493701711946459225 : Int) * 2471837283237 * 2471837283237 := rfl
  have hBridge8 : (q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogY) = N3.frac (74427493701711946459225) (6109979554800472961198169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P04LogY ^ 2) = (q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogY) := pow_two q11EdgeS004G006082P04LogY
  have hBridge10 : (q11EdgeS004G006082P04LogY ^ 2) = N3.frac (74427493701711946459225) (6109979554800472961198169) := hBridge9.trans hBridge8
  have hInt11 : (37331850160079785769542052826082617373456088952561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6109979554800472961198169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (228096841220962254705247504236116551772499035643005390467410311894761060809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5539451818718371458620342749444253014587600625 : Int) * (74427493701711946459225 : Int) * (228096841220962254705247504236116551772499035643005390467410311894761060809 : Int) = (412287515348598378737827773272146214117891643900151837663557147015625 : Int) * 37331850160079785769542052826082617373456088952561 * 6109979554800472961198169 := rfl
  have hBridge15 : (q11EdgeS004G006082P04LogP2 * (q11EdgeS004G006082P04LogY ^ 2)) = N3.frac (412287515348598378737827773272146214117891643900151837663557147015625) (228096841220962254705247504236116551772499035643005390467410311894761060809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (228096841220962254705247504236116551772499035643005390467410311894761060809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (228096841220962254705247504236116551772499035643005390467410311894761060809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (412287515348598378737827773272146214117891643900151837663557147015625 : Int) * 228096841220962254705247504236116551772499035643005390467410311894761060809 = (412287515348598378737827773272146214117891643900151837663557147015625 : Int) * 228096841220962254705247504236116551772499035643005390467410311894761060809 := rfl
  have hBridge19 : (q11EdgeS004G006082P04LogP2 * (q11EdgeS004G006082P04LogY ^ 2)) = q11EdgeS004G006082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P04LogY ^ 2) 2 q11EdgeS004G006082P04LogP2 q11EdgeS004G006082P04LogP3 q11EdgeS004G006082P04LogP2_exact hBridge19
theorem q11EdgeS004G006082P04LogP4_exact : (q11EdgeS004G006082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G006082P04LogP4 := by
  have hBridge1 : q11EdgeS004G006082P04LogP4 = N3.frac (30685526451902273289423596382944490517759348187236807633244901787023407143714341994500390625) (1393667036374649126386894781613263040697380019268889261246668934246500922846209840017154190108458721) := rfl
  have hBridge2 : q11EdgeS004G006082P04LogP3 = N3.frac (412287515348598378737827773272146214117891643900151837663557147015625) (228096841220962254705247504236116551772499035643005390467410311894761060809) := rfl
  have hBridge3 : q11EdgeS004G006082P04LogY = N3.frac (272814027685) (2471837283237) := rfl
  have hInt4 : (2471837283237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2471837283237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6109979554800472961198169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (272814027685 : Int) * (272814027685 : Int) * (6109979554800472961198169 : Int) = (74427493701711946459225 : Int) * 2471837283237 * 2471837283237 := rfl
  have hBridge8 : (q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogY) = N3.frac (74427493701711946459225) (6109979554800472961198169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P04LogY ^ 2) = (q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogY) := pow_two q11EdgeS004G006082P04LogY
  have hBridge10 : (q11EdgeS004G006082P04LogY ^ 2) = N3.frac (74427493701711946459225) (6109979554800472961198169) := hBridge9.trans hBridge8
  have hInt11 : (228096841220962254705247504236116551772499035643005390467410311894761060809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6109979554800472961198169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1393667036374649126386894781613263040697380019268889261246668934246500922846209840017154190108458721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (412287515348598378737827773272146214117891643900151837663557147015625 : Int) * (74427493701711946459225 : Int) * (1393667036374649126386894781613263040697380019268889261246668934246500922846209840017154190108458721 : Int) = (30685526451902273289423596382944490517759348187236807633244901787023407143714341994500390625 : Int) * 228096841220962254705247504236116551772499035643005390467410311894761060809 * 6109979554800472961198169 := rfl
  have hBridge15 : (q11EdgeS004G006082P04LogP3 * (q11EdgeS004G006082P04LogY ^ 2)) = N3.frac (30685526451902273289423596382944490517759348187236807633244901787023407143714341994500390625) (1393667036374649126386894781613263040697380019268889261246668934246500922846209840017154190108458721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1393667036374649126386894781613263040697380019268889261246668934246500922846209840017154190108458721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1393667036374649126386894781613263040697380019268889261246668934246500922846209840017154190108458721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30685526451902273289423596382944490517759348187236807633244901787023407143714341994500390625 : Int) * 1393667036374649126386894781613263040697380019268889261246668934246500922846209840017154190108458721 = (30685526451902273289423596382944490517759348187236807633244901787023407143714341994500390625 : Int) * 1393667036374649126386894781613263040697380019268889261246668934246500922846209840017154190108458721 := rfl
  have hBridge19 : (q11EdgeS004G006082P04LogP3 * (q11EdgeS004G006082P04LogY ^ 2)) = q11EdgeS004G006082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P04LogY ^ 2) 3 q11EdgeS004G006082P04LogP3 q11EdgeS004G006082P04LogP4 q11EdgeS004G006082P04LogP3_exact hBridge19
theorem q11EdgeS004G006082P04LogP5_exact : (q11EdgeS004G006082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G006082P04LogP5 := by
  have hBridge1 : q11EdgeS004G006082P04LogP5 = N3.frac (2283846826732671776623042170446500874929190963043273623641230813475129438952911780307200596382062230653348134765625) (8515277098448473225678980703672641054045243394137453426985675682022811183827475642529056090473490090899024726244746037281849) := rfl
  have hBridge2 : q11EdgeS004G006082P04LogP4 = N3.frac (30685526451902273289423596382944490517759348187236807633244901787023407143714341994500390625) (1393667036374649126386894781613263040697380019268889261246668934246500922846209840017154190108458721) := rfl
  have hBridge3 : q11EdgeS004G006082P04LogY = N3.frac (272814027685) (2471837283237) := rfl
  have hInt4 : (2471837283237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2471837283237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6109979554800472961198169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (272814027685 : Int) * (272814027685 : Int) * (6109979554800472961198169 : Int) = (74427493701711946459225 : Int) * 2471837283237 * 2471837283237 := rfl
  have hBridge8 : (q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogY) = N3.frac (74427493701711946459225) (6109979554800472961198169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P04LogY ^ 2) = (q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogY) := pow_two q11EdgeS004G006082P04LogY
  have hBridge10 : (q11EdgeS004G006082P04LogY ^ 2) = N3.frac (74427493701711946459225) (6109979554800472961198169) := hBridge9.trans hBridge8
  have hInt11 : (1393667036374649126386894781613263040697380019268889261246668934246500922846209840017154190108458721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6109979554800472961198169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8515277098448473225678980703672641054045243394137453426985675682022811183827475642529056090473490090899024726244746037281849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30685526451902273289423596382944490517759348187236807633244901787023407143714341994500390625 : Int) * (74427493701711946459225 : Int) * (8515277098448473225678980703672641054045243394137453426985675682022811183827475642529056090473490090899024726244746037281849 : Int) = (2283846826732671776623042170446500874929190963043273623641230813475129438952911780307200596382062230653348134765625 : Int) * 1393667036374649126386894781613263040697380019268889261246668934246500922846209840017154190108458721 * 6109979554800472961198169 := rfl
  have hBridge15 : (q11EdgeS004G006082P04LogP4 * (q11EdgeS004G006082P04LogY ^ 2)) = N3.frac (2283846826732671776623042170446500874929190963043273623641230813475129438952911780307200596382062230653348134765625) (8515277098448473225678980703672641054045243394137453426985675682022811183827475642529056090473490090899024726244746037281849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8515277098448473225678980703672641054045243394137453426985675682022811183827475642529056090473490090899024726244746037281849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8515277098448473225678980703672641054045243394137453426985675682022811183827475642529056090473490090899024726244746037281849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2283846826732671776623042170446500874929190963043273623641230813475129438952911780307200596382062230653348134765625 : Int) * 8515277098448473225678980703672641054045243394137453426985675682022811183827475642529056090473490090899024726244746037281849 = (2283846826732671776623042170446500874929190963043273623641230813475129438952911780307200596382062230653348134765625 : Int) * 8515277098448473225678980703672641054045243394137453426985675682022811183827475642529056090473490090899024726244746037281849 := rfl
  have hBridge19 : (q11EdgeS004G006082P04LogP4 * (q11EdgeS004G006082P04LogY ^ 2)) = q11EdgeS004G006082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P04LogY ^ 2) 4 q11EdgeS004G006082P04LogP4 q11EdgeS004G006082P04LogP5 q11EdgeS004G006082P04LogP4_exact hBridge19
theorem q11EdgeS004G006082P04LogP6_exact : (q11EdgeS004G006082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G006082P04LogP6 := by
  have hBridge1 : q11EdgeS004G006082P04LogP6 = N3.frac (169980995312320743727216527939355177227080594458126073492709677540611511767202090386083954565662882608708094965245910261765769843994140625) (52028168974980865605833001683211279959387726615421264517219699491906027820735230141378618773930716712295381577354988020167334227446559138046995734481) := rfl
  have hBridge2 : q11EdgeS004G006082P04LogP5 = N3.frac (2283846826732671776623042170446500874929190963043273623641230813475129438952911780307200596382062230653348134765625) (8515277098448473225678980703672641054045243394137453426985675682022811183827475642529056090473490090899024726244746037281849) := rfl
  have hBridge3 : q11EdgeS004G006082P04LogY = N3.frac (272814027685) (2471837283237) := rfl
  have hInt4 : (2471837283237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2471837283237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6109979554800472961198169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (272814027685 : Int) * (272814027685 : Int) * (6109979554800472961198169 : Int) = (74427493701711946459225 : Int) * 2471837283237 * 2471837283237 := rfl
  have hBridge8 : (q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogY) = N3.frac (74427493701711946459225) (6109979554800472961198169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P04LogY ^ 2) = (q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogY) := pow_two q11EdgeS004G006082P04LogY
  have hBridge10 : (q11EdgeS004G006082P04LogY ^ 2) = N3.frac (74427493701711946459225) (6109979554800472961198169) := hBridge9.trans hBridge8
  have hInt11 : (8515277098448473225678980703672641054045243394137453426985675682022811183827475642529056090473490090899024726244746037281849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6109979554800472961198169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52028168974980865605833001683211279959387726615421264517219699491906027820735230141378618773930716712295381577354988020167334227446559138046995734481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2283846826732671776623042170446500874929190963043273623641230813475129438952911780307200596382062230653348134765625 : Int) * (74427493701711946459225 : Int) * (52028168974980865605833001683211279959387726615421264517219699491906027820735230141378618773930716712295381577354988020167334227446559138046995734481 : Int) = (169980995312320743727216527939355177227080594458126073492709677540611511767202090386083954565662882608708094965245910261765769843994140625 : Int) * 8515277098448473225678980703672641054045243394137453426985675682022811183827475642529056090473490090899024726244746037281849 * 6109979554800472961198169 := rfl
  have hBridge15 : (q11EdgeS004G006082P04LogP5 * (q11EdgeS004G006082P04LogY ^ 2)) = N3.frac (169980995312320743727216527939355177227080594458126073492709677540611511767202090386083954565662882608708094965245910261765769843994140625) (52028168974980865605833001683211279959387726615421264517219699491906027820735230141378618773930716712295381577354988020167334227446559138046995734481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52028168974980865605833001683211279959387726615421264517219699491906027820735230141378618773930716712295381577354988020167334227446559138046995734481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (52028168974980865605833001683211279959387726615421264517219699491906027820735230141378618773930716712295381577354988020167334227446559138046995734481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (169980995312320743727216527939355177227080594458126073492709677540611511767202090386083954565662882608708094965245910261765769843994140625 : Int) * 52028168974980865605833001683211279959387726615421264517219699491906027820735230141378618773930716712295381577354988020167334227446559138046995734481 = (169980995312320743727216527939355177227080594458126073492709677540611511767202090386083954565662882608708094965245910261765769843994140625 : Int) * 52028168974980865605833001683211279959387726615421264517219699491906027820735230141378618773930716712295381577354988020167334227446559138046995734481 := rfl
  have hBridge19 : (q11EdgeS004G006082P04LogP5 * (q11EdgeS004G006082P04LogY ^ 2)) = q11EdgeS004G006082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P04LogY ^ 2) 5 q11EdgeS004G006082P04LogP5 q11EdgeS004G006082P04LogP6 q11EdgeS004G006082P04LogP5_exact hBridge19
def q11EdgeS004G006082P04LogPositive : QI := ⟨((502909984881 : Rat) / 549755813888), ((1005819969765 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G006082P04LogPositive_exact : logPos q11EdgeS004G006082P04LogArgument q11EdgeS004G006082P04LogK = q11EdgeS004G006082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G006082P04LogArgument q11EdgeS004G006082P04LogK q11EdgeS004G006082P04LogDown q11EdgeS004G006082P04LogUp q11EdgeS004G006082P04LogY q11EdgeS004G006082P04LogH0 q11EdgeS004G006082P04LogP6 q11EdgeS004G006082P04LogPositive
    q11EdgeS004G006082P04LogDown_exact q11EdgeS004G006082P04LogUp_exact q11EdgeS004G006082P04LogY_exact q11EdgeS004G006082P04LogH0_exact q11EdgeS004G006082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P04LogDown = N3.frac (1372325655461) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G006082P04LogUp = N3.frac (686162827731) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G006082P04LogY = N3.frac (272814027685) (2471837283237) := rfl
  have hBridge7 : q11EdgeS004G006082P04LogH0 = N3.frac (31350395044529817079668638514219156652400582967140036701688823433487738762489290369520914835420154613311876473885368870365388) (31222682694311068494156262580133017198165892445170662565614144167416974340700744022606538998402796999963090662897402136700113) := rfl
  have hBridge8 : q11EdgeS004G006082P04LogP6 = N3.frac (169980995312320743727216527939355177227080594458126073492709677540611511767202090386083954565662882608708094965245910261765769843994140625) (52028168974980865605833001683211279959387726615421264517219699491906027820735230141378618773930716712295381577354988020167334227446559138046995734481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1372325655461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1372325655460 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G006082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2471837283237 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2471837283236 rfl
  have hInt15 : (0 : Int) * 2471837283237 ≤ (272814027685 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 272814027685 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G006082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2471837283237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31222682694311068494156262580133017198165892445170662565614144167416974340700744022606538998402796999963090662897402136700113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (77177391166476766901973840706625601241198177240906193537002922373208823150076266339664314269203260818610780013450235892445886210110905781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (272814027685 : Int) * (31350395044529817079668638514219156652400582967140036701688823433487738762489290369520914835420154613311876473885368870365388 : Int) * (77177391166476766901973840706625601241198177240906193537002922373208823150076266339664314269203260818610780013450235892445886210110905781 : Int) = (8552827541614044324580705798244442269125364563307481418006450762438600718857800902386482740096841279283046737885863202516300137897766780 : Int) * 2471837283237 * 31222682694311068494156262580133017198165892445170662565614144167416974340700744022606538998402796999963090662897402136700113 := rfl
  have hBridge21 : (q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogH0) = N3.frac (8552827541614044324580705798244442269125364563307481418006450762438600718857800902386482740096841279283046737885863202516300137897766780) (77177391166476766901973840706625601241198177240906193537002922373208823150076266339664314269203260818610780013450235892445886210110905781) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (77177391166476766901973840706625601241198177240906193537002922373208823150076266339664314269203260818610780013450235892445886210110905781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (77177391166476766901973840706625601241198177240906193537002922373208823150076266339664314269203260818610780013450235892445886210110905781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (8552827541614044324580705798244442269125364563307481418006450762438600718857800902386482740096841279283046737885863202516300137897766780 : Int) * (77177391166476766901973840706625601241198177240906193537002922373208823150076266339664314269203260818610780013450235892445886210110905781 : Int) = (17105655083228088649161411596488884538250729126614962836012901524877201437715601804772965480193682558566093475771726405032600275795533560 : Int) * 1 * 77177391166476766901973840706625601241198177240906193537002922373208823150076266339664314269203260818610780013450235892445886210110905781 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogH0)) = N3.frac (17105655083228088649161411596488884538250729126614962836012901524877201437715601804772965480193682558566093475771726405032600275795533560) (77177391166476766901973840706625601241198177240906193537002922373208823150076266339664314269203260818610780013450235892445886210110905781) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2471837283237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (52028168974980865605833001683211279959387726615421264517219699491906027820735230141378618773930716712295381577354988020167334227446559138046995734481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (128605167850912273863180860980945818368686381850984575592523488396730545079310310928559280447952426677784488552431413348101104802904064979393742378349242444194997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (272814027685 : Int) * (169980995312320743727216527939355177227080594458126073492709677540611511767202090386083954565662882608708094965245910261765769843994140625 : Int) * (128605167850912273863180860980945818368686381850984575592523488396730545079310310928559280447952426677784488552431413348101104802904064979393742378349242444194997 : Int) = (46373199961059326600796639941236819321076846828225464187060442614231811683087174361578980319611035806388995241932206874986392331204755611446533203125 : Int) * 2471837283237 * 52028168974980865605833001683211279959387726615421264517219699491906027820735230141378618773930716712295381577354988020167334227446559138046995734481 := rfl
  have hBridge31 : (q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogP6) = N3.frac (46373199961059326600796639941236819321076846828225464187060442614231811683087174361578980319611035806388995241932206874986392331204755611446533203125) (128605167850912273863180860980945818368686381850984575592523488396730545079310310928559280447952426677784488552431413348101104802904064979393742378349242444194997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2471837283237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2471837283237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6109979554800472961198169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (272814027685 : Int) * (272814027685 : Int) * (6109979554800472961198169 : Int) = (74427493701711946459225 : Int) * 2471837283237 * 2471837283237 := rfl
  have hBridge36 : (q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogY) = N3.frac (74427493701711946459225) (6109979554800472961198169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G006082P04LogY ^ 2) = (q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogY) := pow_two q11EdgeS004G006082P04LogY
  have hBridge38 : (q11EdgeS004G006082P04LogY ^ 2) = N3.frac (74427493701711946459225) (6109979554800472961198169) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6109979554800472961198169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6109979554800472961198169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6109979554800472961198169 - (74427493701711946459225 : Int) * 1) * (6109979554800472961198169 : Int) = (6035552061098761014738944 : Int) * 1 * 6109979554800472961198169 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G006082P04LogY ^ 2)) = N3.frac (6035552061098761014738944) (6109979554800472961198169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (128605167850912273863180860980945818368686381850984575592523488396730545079310310928559280447952426677784488552431413348101104802904064979393742378349242444194997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6109979554800472961198169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (127038589725014771468271943006298571021259307836323220568935208653184281406829763334111592242861106085261344687515941098925839820347948599628563914918422298755072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6035552061098761014738944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (46373199961059326600796639941236819321076846828225464187060442614231811683087174361578980319611035806388995241932206874986392331204755611446533203125 : Int) * 6109979554800472961198169 * (127038589725014771468271943006298571021259307836323220568935208653184281406829763334111592242861106085261344687515941098925839820347948599628563914918422298755072 : Int) = (46373199961059326600796639941236819321076846828225464187060442614231811683087174361578980319611035806388995241932206874986392331204755611446533203125 : Int) * 128605167850912273863180860980945818368686381850984575592523488396730545079310310928559280447952426677784488552431413348101104802904064979393742378349242444194997 * (6035552061098761014738944 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogP6) / ((1 : Rat) - (q11EdgeS004G006082P04LogY ^ 2))) = N3.frac (46373199961059326600796639941236819321076846828225464187060442614231811683087174361578980319611035806388995241932206874986392331204755611446533203125) (127038589725014771468271943006298571021259307836323220568935208653184281406829763334111592242861106085261344687515941098925839820347948599628563914918422298755072) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (127038589725014771468271943006298571021259307836323220568935208653184281406829763334111592242861106085261344687515941098925839820347948599628563914918422298755072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (63519294862507385734135971503149285510629653918161610284467604326592140703414881667055796121430553042630672343757970549462919910173974299814281957459211149377536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (46373199961059326600796639941236819321076846828225464187060442614231811683087174361578980319611035806388995241932206874986392331204755611446533203125 : Int) * (63519294862507385734135971503149285510629653918161610284467604326592140703414881667055796121430553042630672343757970549462919910173974299814281957459211149377536 : Int) = (46373199961059326600796639941236819321076846828225464187060442614231811683087174361578980319611035806388995241932206874986392331204755611446533203125 : Int) * 1 * 127038589725014771468271943006298571021259307836323220568935208653184281406829763334111592242861106085261344687515941098925839820347948599628563914918422298755072 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogP6) / ((1 : Rat) - (q11EdgeS004G006082P04LogY ^ 2)))) = N3.frac (46373199961059326600796639941236819321076846828225464187060442614231811683087174361578980319611035806388995241932206874986392331204755611446533203125) (63519294862507385734135971503149285510629653918161610284467604326592140703414881667055796121430553042630672343757970549462919910173974299814281957459211149377536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G006082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G006082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G006082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G006082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((686162827731 : Int) * 1099511627776 - (1372325655461 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G006082P04LogUp - q11EdgeS004G006082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1372325655461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1372325655461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1372325655461 : Int) = (1 : Int) * 1099511627776 * (1372325655461 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G006082P04LogUp - q11EdgeS004G006082P04LogDown) / q11EdgeS004G006082P04LogDown) = N3.frac (1) (1372325655461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (77177391166476766901973840706625601241198177240906193537002922373208823150076266339664314269203260818610780013450235892445886210110905781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (63519294862507385734135971503149285510629653918161610284467604326592140703414881667055796121430553042630672343757970549462919910173974299814281957459211149377536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (698712243487581243075495686534642140616926193099777713129143647592513547737563698337613757335736083468937395781337676044092119011913717297957101532051322643152896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((17105655083228088649161411596488884538250729126614962836012901524877201437715601804772965480193682558566093475771726405032600275795533560 : Int) * 63519294862507385734135971503149285510629653918161610284467604326592140703414881667055796121430553042630672343757970549462919910173974299814281957459211149377536 - (46373199961059326600796639941236819321076846828225464187060442614231811683087174361578980319611035806388995241932206874986392331204755611446533203125 : Int) * 77177391166476766901973840706625601241198177240906193537002922373208823150076266339664314269203260818610780013450235892445886210110905781) * (698712243487581243075495686534642140616926193099777713129143647592513547737563698337613757335736083468937395781337676044092119011913717297957101532051322643152896 : Int) = (154863107690522578050424615358818870114851524071032327168919091477027764449578899694270092369196273040739905444260279869837288039003886527737732922155215021206585 : Int) * 77177391166476766901973840706625601241198177240906193537002922373208823150076266339664314269203260818610780013450235892445886210110905781 * 63519294862507385734135971503149285510629653918161610284467604326592140703414881667055796121430553042630672343757970549462919910173974299814281957459211149377536 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogP6) / ((1 : Rat) - (q11EdgeS004G006082P04LogY ^ 2))))) = N3.frac (154863107690522578050424615358818870114851524071032327168919091477027764449578899694270092369196273040739905444260279869837288039003886527737732922155215021206585) (698712243487581243075495686534642140616926193099777713129143647592513547737563698337613757335736083468937395781337676044092119011913717297957101532051322643152896) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G006082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (698712243487581243075495686534642140616926193099777713129143647592513547737563698337613757335736083468937395781337676044092119011913717297957101532051322643152896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (333171960586348172700641482608147688206160637426270348133632491871125005596906518143469694774501840338200281038922155401273784166294916771868277326608334848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((154863107690522578050424615358818870114851524071032327168919091477027764449578899694270092369196273040739905444260279869837288039003886527737732922155215021206585 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 698712243487581243075495686534642140616926193099777713129143647592513547737563698337613757335736083468937395781337676044092119011913717297957101532051322643152896) * (333171960586348172700641482608147688206160637426270348133632491871125005596906518143469694774501840338200281038922155401273784166294916771868277326608334848000000000000000000000 : Int) = (304781689303709757367228937117244702854121403218932470375986532474857007125423699802414065158399599267136179798175943105953508128645485015445295501604806578605234037102521241741 : Int) * 698712243487581243075495686534642140616926193099777713129143647592513547737563698337613757335736083468937395781337676044092119011913717297957101532051322643152896 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogP6) / ((1 : Rat) - (q11EdgeS004G006082P04LogY ^ 2))))) + ((q11EdgeS004G006082P04LogK : Rat) * L2.lo)) = N3.frac (304781689303709757367228937117244702854121403218932470375986532474857007125423699802414065158399599267136179798175943105953508128645485015445295501604806578605234037102521241741) (333171960586348172700641482608147688206160637426270348133632491871125005596906518143469694774501840338200281038922155401273784166294916771868277326608334848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (77177391166476766901973840706625601241198177240906193537002922373208823150076266339664314269203260818610780013450235892445886210110905781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (63519294862507385734135971503149285510629653918161610284467604326592140703414881667055796121430553042630672343757970549462919910173974299814281957459211149377536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (698712243487581243075495686534642140616926193099777713129143647592513547737563698337613757335736083468937395781337676044092119011913717297957101532051322643152896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((17105655083228088649161411596488884538250729126614962836012901524877201437715601804772965480193682558566093475771726405032600275795533560 : Int) * 63519294862507385734135971503149285510629653918161610284467604326592140703414881667055796121430553042630672343757970549462919910173974299814281957459211149377536 + (46373199961059326600796639941236819321076846828225464187060442614231811683087174361578980319611035806388995241932206874986392331204755611446533203125 : Int) * 77177391166476766901973840706625601241198177240906193537002922373208823150076266339664314269203260818610780013450235892445886210110905781) * (698712243487581243075495686534642140616926193099777713129143647592513547737563698337613757335736083468937395781337676044092119011913717297957101532051322643152896 : Int) = (154863107691542788449567920544036396193558734096096017799140051689143094187091999551298010205151010607771348232000837765159796590253587159024237545607038751675335 : Int) * 77177391166476766901973840706625601241198177240906193537002922373208823150076266339664314269203260818610780013450235892445886210110905781 * 63519294862507385734135971503149285510629653918161610284467604326592140703414881667055796121430553042630672343757970549462919910173974299814281957459211149377536 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogP6) / ((1 : Rat) - (q11EdgeS004G006082P04LogY ^ 2))))) = N3.frac (154863107691542788449567920544036396193558734096096017799140051689143094187091999551298010205151010607771348232000837765159796590253587159024237545607038751675335) (698712243487581243075495686534642140616926193099777713129143647592513547737563698337613757335736083468937395781337676044092119011913717297957101532051322643152896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (698712243487581243075495686534642140616926193099777713129143647592513547737563698337613757335736083468937395781337676044092119011913717297957101532051322643152896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1372325655461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (698712243487581243075495686534642140616926193099777713129143647592513547737563698337613757335736083468937395781337676044092119011913717297957101532051322643152896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((154863107691542788449567920544036396193558734096096017799140051689143094187091999551298010205151010607771348232000837765159796590253587159024237545607038751675335 : Int) * 1372325655461 + (1 : Int) * 698712243487581243075495686534642140616926193099777713129143647592513547737563698337613757335736083468937395781337676044092119011913717297957101532051322643152896) * (698712243487581243075495686534642140616926193099777713129143647592513547737563698337613757335736083468937395781337676044092119011913717297957101532051322643152896 : Int) = (154863107692051933083501668264312046062895008765429444762244569241238235231494214363982644210401023572744651239016504691205214886494033297477481026995581223113671 : Int) * 698712243487581243075495686534642140616926193099777713129143647592513547737563698337613757335736083468937395781337676044092119011913717297957101532051322643152896 * 1372325655461 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogP6) / ((1 : Rat) - (q11EdgeS004G006082P04LogY ^ 2))))) + ((q11EdgeS004G006082P04LogUp - q11EdgeS004G006082P04LogDown) / q11EdgeS004G006082P04LogDown)) = N3.frac (154863107692051933083501668264312046062895008765429444762244569241238235231494214363982644210401023572744651239016504691205214886494033297477481026995581223113671) (698712243487581243075495686534642140616926193099777713129143647592513547737563698337613757335736083468937395781337676044092119011913717297957101532051322643152896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G006082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (698712243487581243075495686534642140616926193099777713129143647592513547737563698337613757335736083468937395781337676044092119011913717297957101532051322643152896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (333171960586348172700641482608147688206160637426270348133632491871125005596906518143469694774501840338200281038922155401273784166294916771868277326608334848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((154863107692051933083501668264312046062895008765429444762244569241238235231494214363982644210401023572744651239016504691205214886494033297477481026995581223113671 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 698712243487581243075495686534642140616926193099777713129143647592513547737563698337613757335736083468937395781337676044092119011913717297957101532051322643152896) * (333171960586348172700641482608147688206160637426270348133632491871125005596906518143469694774501840338200281038922155401273784166294916771868277326608334848000000000000000000000 : Int) = (304781689304439010675418217221395836005709356968079770969335228209505830145903120615643180353169608417804495472047918482481706486833868330428587234322454092569430767493094420339 : Int) * 698712243487581243075495686534642140616926193099777713129143647592513547737563698337613757335736083468937395781337676044092119011913717297957101532051322643152896 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogP6) / ((1 : Rat) - (q11EdgeS004G006082P04LogY ^ 2))))) + ((q11EdgeS004G006082P04LogUp - q11EdgeS004G006082P04LogDown) / q11EdgeS004G006082P04LogDown)) + ((q11EdgeS004G006082P04LogK : Rat) * L2.hi)) = N3.frac (304781689304439010675418217221395836005709356968079770969335228209505830145903120615643180353169608417804495472047918482481706486833868330428587234322454092569430767493094420339) (333171960586348172700641482608147688206160637426270348133632491871125005596906518143469694774501840338200281038922155401273784166294916771868277326608334848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (333171960586348172700641482608147688206160637426270348133632491871125005596906518143469694774501840338200281038922155401273784166294916771868277326608334848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1005819969762 : Int) * 333171960586348172700641482608147688206160637426270348133632491871125005596906518143469694774501840338200281038922155401273784166294916771868277326608334848000000000000000000000 ≤ (304781689303709757367228937117244702854121403218932470375986532474857007125423699802414065158399599267136179798175943105953508128645485015445295501604806578605234037102521241741 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134028502532726933302111548897760765363799539914404954248249766911647923635265580816460211693039183686054069289844392678577276310416005554605746675343305672033109100263706198016 rfl
  have hInt114 : (304781689303709757367228937117244702854121403218932470375986532474857007125423699802414065158399599267136179798175943105953508128645485015445295501604806578605234037102521241741 : Int) * 1099511627776 < ((1005819969762 : Int)+1) * 333171960586348172700641482608147688206160637426270348133632491871125005596906518143469694774501840338200281038922155401273784166294916771868277326608334848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199143458053621239398529933710386922842361097511865393885382724959477081961640937327009483081462656652146211749077762722696507855878911217262530651265029175966890899736293801983 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogP6) / ((1 : Rat) - (q11EdgeS004G006082P04LogY ^ 2))))) + ((q11EdgeS004G006082P04LogK : Rat) * L2.lo))) = N3.frac (1005819969762) 1099511627776 := root129_rdn_cert (1005819969762 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (333171960586348172700641482608147688206160637426270348133632491871125005596906518143469694774501840338200281038922155401273784166294916771868277326608334848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1005819969765 : Int)-1) * 333171960586348172700641482608147688206160637426270348133632491871125005596906518143469694774501840338200281038922155401273784166294916771868277326608334848000000000000000000000 < (304781689304439010675418217221395836005709356968079770969335228209505830145903120615643180353169608417804495472047918482481706486833868330428587234322454092569430767493094420339 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 269507073308258946329651809898853374909428712451059343951260346139266874704690667167308865341770507856843506087109962252349745088944195293933326302300273592069232946197051736063 rfl
  have hInt118 : (304781689304439010675418217221395836005709356968079770969335228209505830145903120615643180353169608417804495472047918482481706486833868330428587234322454092569430767493094420339 : Int) * 1099511627776 ≤ (1005819969765 : Int) * 333171960586348172700641482608147688206160637426270348133632491871125005596906518143469694774501840338200281038922155401273784166294916771868277326608334848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63664887278089226370989672709294313296731924975211004182372145731858130892215850976160829432731332481356774951812193148924039077350721477934951024308061255930767053802948263936 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogP6) / ((1 : Rat) - (q11EdgeS004G006082P04LogY ^ 2))))) + ((q11EdgeS004G006082P04LogUp - q11EdgeS004G006082P04LogDown) / q11EdgeS004G006082P04LogDown)) + ((q11EdgeS004G006082P04LogK : Rat) * L2.hi))) = N3.frac (1005819969765) 1099511627776 := root129_rup_cert (1005819969765 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G006082P04LogPositive.lo = N3.frac (502909984881) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G006082P04LogPositive.hi = N3.frac (1005819969765) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1005819969762 : Int) * 549755813888 = (502909984881 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogP6) / ((1 : Rat) - (q11EdgeS004G006082P04LogY ^ 2))))) + ((q11EdgeS004G006082P04LogK : Rat) * L2.lo))) = q11EdgeS004G006082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1005819969765 : Int) * 1099511627776 = (1005819969765 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G006082P04LogY * q11EdgeS004G006082P04LogP6) / ((1 : Rat) - (q11EdgeS004G006082P04LogY ^ 2))))) + ((q11EdgeS004G006082P04LogUp - q11EdgeS004G006082P04LogDown) / q11EdgeS004G006082P04LogDown)) + ((q11EdgeS004G006082P04LogK : Rat) * L2.hi))) = q11EdgeS004G006082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G006082P04LogValue : QI := ⟨((502909984881 : Rat) / 549755813888), ((1005819969765 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G006082P04LogValue_exact : logI q11EdgeS004G006082P04LogArgument = q11EdgeS004G006082P04LogValue := by
  refine q11LogI082_exact q11EdgeS004G006082P04LogArgument q11EdgeS004G006082P04LogK q11EdgeS004G006082P04LogPositive q11EdgeS004G006082P04LogValue q11EdgeS004G006082P04LogK_exact q11EdgeS004G006082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P04LogArgument = N3.frac (4600425388601369256256602363429104478088921) (1842937639238312068403657790713748025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1842937639238312068403657790713748025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1842937639238312068403657790713748024999999 rfl
  have hInt7 : (0 : Int) * 1842937639238312068403657790713748025000000 < (4600425388601369256256602363429104478088921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4600425388601369256256602363429104478088920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G006082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G006082P04LogPositive.lo = N3.frac (502909984881) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G006082P04LogPositive.hi = N3.frac (1005819969765) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G006082P04LogValue.lo = N3.frac (502909984881) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G006082P04LogValue.hi = N3.frac (1005819969765) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (502909984881 : Int) * 549755813888 = (502909984881 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G006082P04LogPositive.lo = q11EdgeS004G006082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1005819969765 : Int) * 1099511627776 = (1005819969765 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G006082P04LogPositive.hi = q11EdgeS004G006082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G006082P04AtanMagnitude : Rat := ((1973684936654081360411 : Rat) / 839638707675000000000)
def q11EdgeS004G006082P04AtanReduced : Rat := ((839638707675000000000 : Rat) / 1973684936654081360411)
def q11EdgeS004G006082P04AtanRatio : Rat := ((-294407521304081360411 : Rat) / 4787008580983162720822)
def q11EdgeS004G006082P04AtanDown : Rat := ((-67621456595 : Rat) / 1099511627776)
def q11EdgeS004G006082P04AtanUp : Rat := ((-33810728297 : Rat) / 549755813888)
def q11EdgeS004G006082P04AtanIndex : Nat := 2
theorem q11EdgeS004G006082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G006082P04AtanArgument = q11EdgeS004G006082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G006082P04AtanArgument = N3.frac (1973684936654081360411) (839638707675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (839638707675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 839638707674999999999 rfl
  have hInt5 : (0 : Int) * 839638707675000000000 ≤ (1973684936654081360411 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1973684936654081360411 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G006082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G006082P04AtanMagnitude = N3.frac (1973684936654081360411) (839638707675000000000) := rfl
  have hInt8 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1973684936654081360411 : Int) * 839638707675000000000 = (1973684936654081360411 : Int) * 839638707675000000000 := rfl
  have hBridge11 : q11EdgeS004G006082P04AtanArgument = q11EdgeS004G006082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G006082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G006082P04AtanMagnitude = q11EdgeS004G006082P04AtanReduced := by
  have hBridge1 : q11EdgeS004G006082P04AtanMagnitude = N3.frac (1973684936654081360411) (839638707675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (839638707675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 839638707674999999999 rfl
  have hInt5 : (1 : Int) * 839638707675000000000 < (1973684936654081360411 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134046228979081360410 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G006082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1973684936654081360411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1973684936654081360411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 839638707675000000000 * (1973684936654081360411 : Int) = (839638707675000000000 : Int) * 1 * (1973684936654081360411 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G006082P04AtanMagnitude) = N3.frac (839638707675000000000) (1973684936654081360411) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G006082P04AtanReduced = N3.frac (839638707675000000000) (1973684936654081360411) := rfl
  have hInt14 : (1973684936654081360411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1973684936654081360411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (839638707675000000000 : Int) * 1973684936654081360411 = (839638707675000000000 : Int) * 1973684936654081360411 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G006082P04AtanMagnitude) = q11EdgeS004G006082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G006082P04AtanIndex_exact : atIdx q11EdgeS004G006082P04AtanReduced = q11EdgeS004G006082P04AtanIndex := by
  have hBridge1 : q11EdgeS004G006082P04AtanReduced = N3.frac (839638707675000000000) (1973684936654081360411) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1973684936654081360411 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1973684936654081360410 rfl
  have hInt12 : (1 : Int) * 1973684936654081360411 ≤ (839638707675000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4743424724745918639589 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G006082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1973684936654081360411 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1973684936654081360410 rfl
  have hInt24 : (3 : Int) * 1973684936654081360411 ≤ (839638707675000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 796054851437755918767 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G006082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (1973684936654081360411 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1973684936654081360410 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (839638707675000000000 : Int) * 8 < (5 : Int) * 1973684936654081360411 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3151315021870406802054 rfl
  have hBridge37 : q11EdgeS004G006082P04AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G006082P04AtanIndex]
theorem q11EdgeS004G006082P04AtanRatio_exact : (q11EdgeS004G006082P04AtanReduced - (q11EdgeS004G006082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G006082P04AtanReduced * ((q11EdgeS004G006082P04AtanIndex : Rat) / 4)) = q11EdgeS004G006082P04AtanRatio := by
  have hBridge1 : q11EdgeS004G006082P04AtanReduced = N3.frac (839638707675000000000) (1973684936654081360411) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G006082P04AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G006082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G006082P04AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G006082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1973684936654081360411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3947369873308162720822 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((839638707675000000000 : Int) * 2 - (1 : Int) * 1973684936654081360411) * (3947369873308162720822 : Int) = (-294407521304081360411 : Int) * 1973684936654081360411 * 2 := rfl
  have hBridge16 : (q11EdgeS004G006082P04AtanReduced - ((q11EdgeS004G006082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-294407521304081360411) (3947369873308162720822) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1973684936654081360411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1973684936654081360411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (839638707675000000000 : Int) * (1 : Int) * (1973684936654081360411 : Int) = (419819353837500000000 : Int) * 1973684936654081360411 * 2 := rfl
  have hBridge22 : (q11EdgeS004G006082P04AtanReduced * ((q11EdgeS004G006082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (419819353837500000000) (1973684936654081360411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1973684936654081360411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1973684936654081360411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1973684936654081360411 + (419819353837500000000 : Int) * 1) * (1973684936654081360411 : Int) = (2393504290491581360411 : Int) * 1 * 1973684936654081360411 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G006082P04AtanReduced * ((q11EdgeS004G006082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2393504290491581360411) (1973684936654081360411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3947369873308162720822 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1973684936654081360411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4787008580983162720822 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2393504290491581360411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-294407521304081360411 : Int) * 1973684936654081360411 * (4787008580983162720822 : Int) = (-294407521304081360411 : Int) * 3947369873308162720822 * (2393504290491581360411 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G006082P04AtanReduced - ((q11EdgeS004G006082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G006082P04AtanReduced * ((q11EdgeS004G006082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-294407521304081360411) (4787008580983162720822) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G006082P04AtanRatio = N3.frac (-294407521304081360411) (4787008580983162720822) := rfl
  have hInt35 : (4787008580983162720822 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4787008580983162720822 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-294407521304081360411 : Int) * 4787008580983162720822 = (-294407521304081360411 : Int) * 4787008580983162720822 := rfl
  have hBridge38 : ((q11EdgeS004G006082P04AtanReduced - ((q11EdgeS004G006082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G006082P04AtanReduced * ((q11EdgeS004G006082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G006082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G006082P04AtanDown_exact : rdn q11EdgeS004G006082P04AtanRatio = q11EdgeS004G006082P04AtanDown := by
  have hBridge1 : q11EdgeS004G006082P04AtanRatio = N3.frac (-294407521304081360411) (4787008580983162720822) := rfl
  have hInt2 : 0 < (4787008580983162720822 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-67621456595 : Int) * 4787008580983162720822 ≤ (-294407521304081360411 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 297585494047841345154 rfl
  have hInt4 : (-294407521304081360411 : Int) * 1099511627776 < ((-67621456595 : Int)+1) * 4787008580983162720822 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4489423086935321375667 rfl
  have hBridge5 : (rdn q11EdgeS004G006082P04AtanRatio) = N3.frac (-67621456595) 1099511627776 := root129_rdn_cert (-67621456595 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G006082P04AtanDown = N3.frac (-67621456595) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-67621456595 : Int) * 1099511627776 = (-67621456595 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G006082P04AtanRatio) = q11EdgeS004G006082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G006082P04AtanUp_exact : rup q11EdgeS004G006082P04AtanRatio = q11EdgeS004G006082P04AtanUp := by
  have hBridge1 : q11EdgeS004G006082P04AtanRatio = N3.frac (-294407521304081360411) (4787008580983162720822) := rfl
  have hInt2 : 0 < (4787008580983162720822 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-67621456594 : Int)-1) * 4787008580983162720822 < (-294407521304081360411 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 297585494047841345153 rfl
  have hInt4 : (-294407521304081360411 : Int) * 1099511627776 ≤ (-67621456594 : Int) * 4787008580983162720822 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4489423086935321375668 rfl
  have hBridge5 : (rup q11EdgeS004G006082P04AtanRatio) = N3.frac (-67621456594) 1099511627776 := root129_rup_cert (-67621456594 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G006082P04AtanUp = N3.frac (-33810728297) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-67621456594 : Int) * 549755813888 = (-33810728297 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G006082P04AtanRatio) = q11EdgeS004G006082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G006082P04AtanH0 : Rat := ((23211013785438179718108544203702750943994930179426340016464194138300653214056149752342860300984666455001641905285453651309 : Rat) / (9 * 2 ^ 400))
def q11EdgeS004G006082P04AtanH1 : Rat := ((6393457734473154277886680856691340854181716552470780370957995819918024586824219430724240366067483 : Rat) / (9 * 2 ^ 320))
def q11EdgeS004G006082P04AtanH2 : Rat := ((15858787745421693793898950034273532841543779175015415074355579803461614609 : Rat) / (45 * 2 ^ 240))
def q11EdgeS004G006082P04AtanH3 : Rat := ((13114938429905233019884482446857747289237634256109 : Rat) / (63 * 2 ^ 160))
def q11EdgeS004G006082P04AtanH4 : Rat := ((1205184551202968700074701 : Rat) / (9 * 2 ^ 80))
def q11EdgeS004G006082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G006082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G006082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G006082P04AtanP1 : Rat := ((4572661392029468994025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G006082P04AtanP2 : Rat := ((20909232206156881126479260787208845485700625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G006082P04AtanP3 : Rat := ((95610838846072729061135759388498267798781410271815259941063765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G006082P04AtanP4 : Rat := ((437195991450988154240612049773805611575498072504727004170527674004681279961347125390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G006082P04AtanP5 : Rat := ((1999149230857979319205210919448325627871355609481811733005435696058925546250736353045104146919087253916015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G006082P04AtanP6 : Rat := ((9141432504849689984803349234759412465945594402404104989651037676813407482162934666110612177975742498522126763350354722304931640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G006082P04AtanH6_exact : hsum (-q11EdgeS004G006082P04AtanDown ^ 2) 6 0 = q11EdgeS004G006082P04AtanH6 := by
  have hBridge1 : q11EdgeS004G006082P04AtanDown = N3.frac (-67621456595) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-67621456595 : Int) * (-67621456595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4572661392029468994025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082P04AtanDown * q11EdgeS004G006082P04AtanDown) = N3.frac (4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P04AtanDown ^ 2) = (q11EdgeS004G006082P04AtanDown * q11EdgeS004G006082P04AtanDown) := pow_two q11EdgeS004G006082P04AtanDown
  have hBridge8 : (q11EdgeS004G006082P04AtanDown ^ 2) = N3.frac (4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P04AtanDown ^ 2)) = N3.frac (-4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G006082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G006082P04AtanH5_exact : hsum (-q11EdgeS004G006082P04AtanDown ^ 2) 5 1 = q11EdgeS004G006082P04AtanH5 := by
  have hBridge1 : q11EdgeS004G006082P04AtanDown = N3.frac (-67621456595) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-67621456595 : Int) * (-67621456595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4572661392029468994025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082P04AtanDown * q11EdgeS004G006082P04AtanDown) = N3.frac (4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P04AtanDown ^ 2) = (q11EdgeS004G006082P04AtanDown * q11EdgeS004G006082P04AtanDown) := pow_two q11EdgeS004G006082P04AtanDown
  have hBridge8 : (q11EdgeS004G006082P04AtanDown ^ 2) = N3.frac (4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P04AtanDown ^ 2)) = N3.frac (-4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4572661392029468994025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P04AtanDown ^ 2)) * q11EdgeS004G006082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G006082P04AtanDown ^ 2)) * q11EdgeS004G006082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G006082P04AtanDown ^ 2)) * q11EdgeS004G006082P04AtanH6)) = q11EdgeS004G006082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P04AtanDown ^ 2) 5 0 q11EdgeS004G006082P04AtanH6 q11EdgeS004G006082P04AtanH5 q11EdgeS004G006082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_861158f6cc401f80 : q11EdgeS004G006082P04AtanH4 = N3.frac (1205184551202968700074701) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G006082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P04AtanH4_exact : hsum (-q11EdgeS004G006082P04AtanDown ^ 2) 4 2 = q11EdgeS004G006082P04AtanH4 := by
  have hBridge1 : q11EdgeS004G006082P04AtanDown = N3.frac (-67621456595) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-67621456595 : Int) * (-67621456595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4572661392029468994025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082P04AtanDown * q11EdgeS004G006082P04AtanDown) = N3.frac (4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P04AtanDown ^ 2) = (q11EdgeS004G006082P04AtanDown * q11EdgeS004G006082P04AtanDown) := pow_two q11EdgeS004G006082P04AtanDown
  have hBridge8 : (q11EdgeS004G006082P04AtanDown ^ 2) = N3.frac (4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P04AtanDown ^ 2)) = N3.frac (-4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P04AtanH4 = N3.frac (1205184551202968700074701) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_861158f6cc401f80
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-4572661392029468994025 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-415696490184497181275 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P04AtanDown ^ 2)) * q11EdgeS004G006082P04AtanH5) = N3.frac (-415696490184497181275) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-415696490184497181275 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1205184551202968700074701 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G006082P04AtanDown ^ 2)) * q11EdgeS004G006082P04AtanH5)) = N3.frac (1205184551202968700074701) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1205184551202968700074701 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1205184551202968700074701 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G006082P04AtanDown ^ 2)) * q11EdgeS004G006082P04AtanH5)) = q11EdgeS004G006082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P04AtanDown ^ 2) 4 1 q11EdgeS004G006082P04AtanH5 q11EdgeS004G006082P04AtanH4 q11EdgeS004G006082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e2e679b985848375 : q11EdgeS004G006082P04AtanH3 = N3.frac (13114938429905233019884482446857747289237634256109) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G006082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P04AtanH3_exact : hsum (-q11EdgeS004G006082P04AtanDown ^ 2) 3 3 = q11EdgeS004G006082P04AtanH3 := by
  have hBridge1 : q11EdgeS004G006082P04AtanDown = N3.frac (-67621456595) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-67621456595 : Int) * (-67621456595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4572661392029468994025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082P04AtanDown * q11EdgeS004G006082P04AtanDown) = N3.frac (4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P04AtanDown ^ 2) = (q11EdgeS004G006082P04AtanDown * q11EdgeS004G006082P04AtanDown) := pow_two q11EdgeS004G006082P04AtanDown
  have hBridge8 : (q11EdgeS004G006082P04AtanDown ^ 2) = N3.frac (4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P04AtanDown ^ 2)) = N3.frac (-4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P04AtanH3 = N3.frac (13114938429905233019884482446857747289237634256109) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e2e679b985848375
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P04AtanH4 = N3.frac (1205184551202968700074701) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_861158f6cc401f80
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-4572661392029468994025 : Int) * (1205184551202968700074701 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-5510900867556177706954435369828555380822661525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P04AtanDown ^ 2)) * q11EdgeS004G006082P04AtanH4) = N3.frac (-5510900867556177706954435369828555380822661525) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-5510900867556177706954435369828555380822661525 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13114938429905233019884482446857747289237634256109 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G006082P04AtanDown ^ 2)) * q11EdgeS004G006082P04AtanH4)) = N3.frac (13114938429905233019884482446857747289237634256109) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13114938429905233019884482446857747289237634256109 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13114938429905233019884482446857747289237634256109 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G006082P04AtanDown ^ 2)) * q11EdgeS004G006082P04AtanH4)) = q11EdgeS004G006082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P04AtanDown ^ 2) 3 2 q11EdgeS004G006082P04AtanH4 q11EdgeS004G006082P04AtanH3 q11EdgeS004G006082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_16c4ebf44a3fc209 : q11EdgeS004G006082P04AtanH2 = N3.frac (15858787745421693793898950034273532841543779175015415074355579803461614609) (((45 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G006082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P04AtanH2_exact : hsum (-q11EdgeS004G006082P04AtanDown ^ 2) 2 4 = q11EdgeS004G006082P04AtanH2 := by
  have hBridge1 : q11EdgeS004G006082P04AtanDown = N3.frac (-67621456595) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-67621456595 : Int) * (-67621456595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4572661392029468994025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082P04AtanDown * q11EdgeS004G006082P04AtanDown) = N3.frac (4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P04AtanDown ^ 2) = (q11EdgeS004G006082P04AtanDown * q11EdgeS004G006082P04AtanDown) := pow_two q11EdgeS004G006082P04AtanDown
  have hBridge8 : (q11EdgeS004G006082P04AtanDown ^ 2) = N3.frac (4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P04AtanDown ^ 2)) = N3.frac (-4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P04AtanH2 = N3.frac (15858787745421693793898950034273532841543779175015415074355579803461614609) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_16c4ebf44a3fc209
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P04AtanH3 = N3.frac (13114938429905233019884482446857747289237634256109) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e2e679b985848375
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-4572661392029468994025 : Int) * (13114938429905233019884482446857747289237634256109 : Int) * (((9 * 2 ^ 240 : Nat) : Int) : Int) = (-8567167516753034470145494482546760180715179373031109747775201634392675 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P04AtanDown ^ 2)) * q11EdgeS004G006082P04AtanH3) = N3.frac (-8567167516753034470145494482546760180715179373031109747775201634392675) (((9 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 240 : Nat) : Int) + (-8567167516753034470145494482546760180715179373031109747775201634392675 : Int) * 5) * (((45 * 2 ^ 240 : Nat) : Int) : Int) = (15858787745421693793898950034273532841543779175015415074355579803461614609 : Int) * 5 * ((9 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G006082P04AtanDown ^ 2)) * q11EdgeS004G006082P04AtanH3)) = N3.frac (15858787745421693793898950034273532841543779175015415074355579803461614609) (((45 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (15858787745421693793898950034273532841543779175015415074355579803461614609 : Int) * ((45 * 2 ^ 240 : Nat) : Int) = (15858787745421693793898950034273532841543779175015415074355579803461614609 : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G006082P04AtanDown ^ 2)) * q11EdgeS004G006082P04AtanH3)) = q11EdgeS004G006082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P04AtanDown ^ 2) 2 3 q11EdgeS004G006082P04AtanH3 q11EdgeS004G006082P04AtanH2 q11EdgeS004G006082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_356c0820db8f7b16 : q11EdgeS004G006082P04AtanH1 = N3.frac (6393457734473154277886680856691340854181716552470780370957995819918024586824219430724240366067483) (((9 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G006082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P04AtanH1_exact : hsum (-q11EdgeS004G006082P04AtanDown ^ 2) 1 5 = q11EdgeS004G006082P04AtanH1 := by
  have hBridge1 : q11EdgeS004G006082P04AtanDown = N3.frac (-67621456595) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-67621456595 : Int) * (-67621456595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4572661392029468994025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082P04AtanDown * q11EdgeS004G006082P04AtanDown) = N3.frac (4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P04AtanDown ^ 2) = (q11EdgeS004G006082P04AtanDown * q11EdgeS004G006082P04AtanDown) := pow_two q11EdgeS004G006082P04AtanDown
  have hBridge8 : (q11EdgeS004G006082P04AtanDown ^ 2) = N3.frac (4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P04AtanDown ^ 2)) = N3.frac (-4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P04AtanH1 = N3.frac (6393457734473154277886680856691340854181716552470780370957995819918024586824219430724240366067483) (((9 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_356c0820db8f7b16
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P04AtanH2 = N3.frac (15858787745421693793898950034273532841543779175015415074355579803461614609) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_16c4ebf44a3fc209
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((9 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-4572661392029468994025 : Int) * (15858787745421693793898950034273532841543779175015415074355579803461614609 : Int) * (((9 * 2 ^ 320 : Nat) : Int) : Int) = (-14503373289575969298384261817315489626397014599177938883129003548634590517702219344645894742245 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P04AtanDown ^ 2)) * q11EdgeS004G006082P04AtanH2) = N3.frac (-14503373289575969298384261817315489626397014599177938883129003548634590517702219344645894742245) (((9 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((9 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 320 : Nat) : Int) + (-14503373289575969298384261817315489626397014599177938883129003548634590517702219344645894742245 : Int) * 3) * (((9 * 2 ^ 320 : Nat) : Int) : Int) = (6393457734473154277886680856691340854181716552470780370957995819918024586824219430724240366067483 : Int) * 3 * ((9 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G006082P04AtanDown ^ 2)) * q11EdgeS004G006082P04AtanH2)) = N3.frac (6393457734473154277886680856691340854181716552470780370957995819918024586824219430724240366067483) (((9 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (6393457734473154277886680856691340854181716552470780370957995819918024586824219430724240366067483 : Int) * ((9 * 2 ^ 320 : Nat) : Int) = (6393457734473154277886680856691340854181716552470780370957995819918024586824219430724240366067483 : Int) * ((9 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G006082P04AtanDown ^ 2)) * q11EdgeS004G006082P04AtanH2)) = q11EdgeS004G006082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P04AtanDown ^ 2) 1 4 q11EdgeS004G006082P04AtanH2 q11EdgeS004G006082P04AtanH1 q11EdgeS004G006082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c1ecc80b7b6ddc29 : q11EdgeS004G006082P04AtanH0 = N3.frac (23211013785438179718108544203702750943994930179426340016464194138300653214056149752342860300984666455001641905285453651309) (((9 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G006082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P04AtanH0_exact : hsum (-q11EdgeS004G006082P04AtanDown ^ 2) 0 6 = q11EdgeS004G006082P04AtanH0 := by
  have hBridge1 : q11EdgeS004G006082P04AtanDown = N3.frac (-67621456595) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-67621456595 : Int) * (-67621456595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4572661392029468994025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082P04AtanDown * q11EdgeS004G006082P04AtanDown) = N3.frac (4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P04AtanDown ^ 2) = (q11EdgeS004G006082P04AtanDown * q11EdgeS004G006082P04AtanDown) := pow_two q11EdgeS004G006082P04AtanDown
  have hBridge8 : (q11EdgeS004G006082P04AtanDown ^ 2) = N3.frac (4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P04AtanDown ^ 2)) = N3.frac (-4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P04AtanH0 = N3.frac (23211013785438179718108544203702750943994930179426340016464194138300653214056149752342860300984666455001641905285453651309) (((9 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c1ecc80b7b6ddc29
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P04AtanH1 = N3.frac (6393457734473154277886680856691340854181716552470780370957995819918024586824219430724240366067483) (((9 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_356c0820db8f7b16
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-4572661392029468994025 : Int) * (6393457734473154277886680856691340854181716552470780370957995819918024586824219430724240366067483 : Int) * (((9 * 2 ^ 400 : Nat) : Int) : Int) = (-29235117343997588794728344324355924972421956036671599011740070565175384095420999323947878536574027921486642469273789075 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P04AtanDown ^ 2)) * q11EdgeS004G006082P04AtanH1) = N3.frac (-29235117343997588794728344324355924972421956036671599011740070565175384095420999323947878536574027921486642469273789075) (((9 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((9 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 400 : Nat) : Int) + (-29235117343997588794728344324355924972421956036671599011740070565175384095420999323947878536574027921486642469273789075 : Int) * 1) * (((9 * 2 ^ 400 : Nat) : Int) : Int) = (23211013785438179718108544203702750943994930179426340016464194138300653214056149752342860300984666455001641905285453651309 : Int) * 1 * ((9 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G006082P04AtanDown ^ 2)) * q11EdgeS004G006082P04AtanH1)) = N3.frac (23211013785438179718108544203702750943994930179426340016464194138300653214056149752342860300984666455001641905285453651309) (((9 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (23211013785438179718108544203702750943994930179426340016464194138300653214056149752342860300984666455001641905285453651309 : Int) * ((9 * 2 ^ 400 : Nat) : Int) = (23211013785438179718108544203702750943994930179426340016464194138300653214056149752342860300984666455001641905285453651309 : Int) * ((9 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G006082P04AtanDown ^ 2)) * q11EdgeS004G006082P04AtanH1)) = q11EdgeS004G006082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P04AtanDown ^ 2) 0 5 q11EdgeS004G006082P04AtanH1 q11EdgeS004G006082P04AtanH0 q11EdgeS004G006082P04AtanH1_exact hBridge33
theorem q11EdgeS004G006082P04AtanP0_exact : (q11EdgeS004G006082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G006082P04AtanP0 := by
  have hBridge1 : q11EdgeS004G006082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G006082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7bf49432d95ee506 : q11EdgeS004G006082P04AtanP1 = N3.frac (4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G006082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P04AtanP1_exact : (q11EdgeS004G006082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G006082P04AtanP1 := by
  have hBridge1 : q11EdgeS004G006082P04AtanP1 = N3.frac (4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7bf49432d95ee506
  have hBridge2 : q11EdgeS004G006082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G006082P04AtanDown = N3.frac (-67621456595) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-67621456595 : Int) * (-67621456595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4572661392029468994025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082P04AtanDown * q11EdgeS004G006082P04AtanDown) = N3.frac (4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P04AtanDown ^ 2) = (q11EdgeS004G006082P04AtanDown * q11EdgeS004G006082P04AtanDown) := pow_two q11EdgeS004G006082P04AtanDown
  have hBridge10 : (q11EdgeS004G006082P04AtanDown ^ 2) = N3.frac (4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4572661392029468994025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4572661392029468994025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P04AtanP0 * (q11EdgeS004G006082P04AtanDown ^ 2)) = N3.frac (4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4572661392029468994025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4572661392029468994025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P04AtanP0 * (q11EdgeS004G006082P04AtanDown ^ 2)) = q11EdgeS004G006082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P04AtanDown ^ 2) 0 q11EdgeS004G006082P04AtanP0 q11EdgeS004G006082P04AtanP1 q11EdgeS004G006082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_aadba9d39066b2e0 : q11EdgeS004G006082P04AtanP2 = N3.frac (20909232206156881126479260787208845485700625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G006082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P04AtanP2_exact : (q11EdgeS004G006082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G006082P04AtanP2 := by
  have hBridge1 : q11EdgeS004G006082P04AtanP2 = N3.frac (20909232206156881126479260787208845485700625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aadba9d39066b2e0
  have hBridge2 : q11EdgeS004G006082P04AtanP1 = N3.frac (4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7bf49432d95ee506
  have hBridge3 : q11EdgeS004G006082P04AtanDown = N3.frac (-67621456595) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-67621456595 : Int) * (-67621456595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4572661392029468994025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082P04AtanDown * q11EdgeS004G006082P04AtanDown) = N3.frac (4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P04AtanDown ^ 2) = (q11EdgeS004G006082P04AtanDown * q11EdgeS004G006082P04AtanDown) := pow_two q11EdgeS004G006082P04AtanDown
  have hBridge10 : (q11EdgeS004G006082P04AtanDown ^ 2) = N3.frac (4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4572661392029468994025 : Int) * (4572661392029468994025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (20909232206156881126479260787208845485700625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P04AtanP1 * (q11EdgeS004G006082P04AtanDown ^ 2)) = N3.frac (20909232206156881126479260787208845485700625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20909232206156881126479260787208845485700625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (20909232206156881126479260787208845485700625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P04AtanP1 * (q11EdgeS004G006082P04AtanDown ^ 2)) = q11EdgeS004G006082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P04AtanDown ^ 2) 1 q11EdgeS004G006082P04AtanP1 q11EdgeS004G006082P04AtanP2 q11EdgeS004G006082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f826a9bc3720176f : q11EdgeS004G006082P04AtanP3 = N3.frac (95610838846072729061135759388498267798781410271815259941063765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G006082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P04AtanP3_exact : (q11EdgeS004G006082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G006082P04AtanP3 := by
  have hBridge1 : q11EdgeS004G006082P04AtanP3 = N3.frac (95610838846072729061135759388498267798781410271815259941063765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f826a9bc3720176f
  have hBridge2 : q11EdgeS004G006082P04AtanP2 = N3.frac (20909232206156881126479260787208845485700625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aadba9d39066b2e0
  have hBridge3 : q11EdgeS004G006082P04AtanDown = N3.frac (-67621456595) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-67621456595 : Int) * (-67621456595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4572661392029468994025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082P04AtanDown * q11EdgeS004G006082P04AtanDown) = N3.frac (4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P04AtanDown ^ 2) = (q11EdgeS004G006082P04AtanDown * q11EdgeS004G006082P04AtanDown) := pow_two q11EdgeS004G006082P04AtanDown
  have hBridge10 : (q11EdgeS004G006082P04AtanDown ^ 2) = N3.frac (4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20909232206156881126479260787208845485700625 : Int) * (4572661392029468994025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (95610838846072729061135759388498267798781410271815259941063765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P04AtanP2 * (q11EdgeS004G006082P04AtanDown ^ 2)) = N3.frac (95610838846072729061135759388498267798781410271815259941063765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (95610838846072729061135759388498267798781410271815259941063765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (95610838846072729061135759388498267798781410271815259941063765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P04AtanP2 * (q11EdgeS004G006082P04AtanDown ^ 2)) = q11EdgeS004G006082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P04AtanDown ^ 2) 2 q11EdgeS004G006082P04AtanP2 q11EdgeS004G006082P04AtanP3 q11EdgeS004G006082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c1f49de6f3b31246 : q11EdgeS004G006082P04AtanP4 = N3.frac (437195991450988154240612049773805611575498072504727004170527674004681279961347125390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G006082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P04AtanP4_exact : (q11EdgeS004G006082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G006082P04AtanP4 := by
  have hBridge1 : q11EdgeS004G006082P04AtanP4 = N3.frac (437195991450988154240612049773805611575498072504727004170527674004681279961347125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c1f49de6f3b31246
  have hBridge2 : q11EdgeS004G006082P04AtanP3 = N3.frac (95610838846072729061135759388498267798781410271815259941063765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f826a9bc3720176f
  have hBridge3 : q11EdgeS004G006082P04AtanDown = N3.frac (-67621456595) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-67621456595 : Int) * (-67621456595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4572661392029468994025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082P04AtanDown * q11EdgeS004G006082P04AtanDown) = N3.frac (4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P04AtanDown ^ 2) = (q11EdgeS004G006082P04AtanDown * q11EdgeS004G006082P04AtanDown) := pow_two q11EdgeS004G006082P04AtanDown
  have hBridge10 : (q11EdgeS004G006082P04AtanDown ^ 2) = N3.frac (4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (95610838846072729061135759388498267798781410271815259941063765625 : Int) * (4572661392029468994025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (437195991450988154240612049773805611575498072504727004170527674004681279961347125390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P04AtanP3 * (q11EdgeS004G006082P04AtanDown ^ 2)) = N3.frac (437195991450988154240612049773805611575498072504727004170527674004681279961347125390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (437195991450988154240612049773805611575498072504727004170527674004681279961347125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (437195991450988154240612049773805611575498072504727004170527674004681279961347125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P04AtanP3 * (q11EdgeS004G006082P04AtanDown ^ 2)) = q11EdgeS004G006082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P04AtanDown ^ 2) 3 q11EdgeS004G006082P04AtanP3 q11EdgeS004G006082P04AtanP4 q11EdgeS004G006082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d2c25931eb7a0ca5 : q11EdgeS004G006082P04AtanP5 = N3.frac (1999149230857979319205210919448325627871355609481811733005435696058925546250736353045104146919087253916015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G006082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P04AtanP5_exact : (q11EdgeS004G006082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G006082P04AtanP5 := by
  have hBridge1 : q11EdgeS004G006082P04AtanP5 = N3.frac (1999149230857979319205210919448325627871355609481811733005435696058925546250736353045104146919087253916015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d2c25931eb7a0ca5
  have hBridge2 : q11EdgeS004G006082P04AtanP4 = N3.frac (437195991450988154240612049773805611575498072504727004170527674004681279961347125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c1f49de6f3b31246
  have hBridge3 : q11EdgeS004G006082P04AtanDown = N3.frac (-67621456595) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-67621456595 : Int) * (-67621456595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4572661392029468994025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082P04AtanDown * q11EdgeS004G006082P04AtanDown) = N3.frac (4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P04AtanDown ^ 2) = (q11EdgeS004G006082P04AtanDown * q11EdgeS004G006082P04AtanDown) := pow_two q11EdgeS004G006082P04AtanDown
  have hBridge10 : (q11EdgeS004G006082P04AtanDown ^ 2) = N3.frac (4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (437195991450988154240612049773805611575498072504727004170527674004681279961347125390625 : Int) * (4572661392029468994025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1999149230857979319205210919448325627871355609481811733005435696058925546250736353045104146919087253916015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P04AtanP4 * (q11EdgeS004G006082P04AtanDown ^ 2)) = N3.frac (1999149230857979319205210919448325627871355609481811733005435696058925546250736353045104146919087253916015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1999149230857979319205210919448325627871355609481811733005435696058925546250736353045104146919087253916015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1999149230857979319205210919448325627871355609481811733005435696058925546250736353045104146919087253916015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P04AtanP4 * (q11EdgeS004G006082P04AtanDown ^ 2)) = q11EdgeS004G006082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P04AtanDown ^ 2) 4 q11EdgeS004G006082P04AtanP4 q11EdgeS004G006082P04AtanP5 q11EdgeS004G006082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_34b1242e1842a08b : q11EdgeS004G006082P04AtanP6 = N3.frac (9141432504849689984803349234759412465945594402404104989651037676813407482162934666110612177975742498522126763350354722304931640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G006082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P04AtanP6_exact : (q11EdgeS004G006082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G006082P04AtanP6 := by
  have hBridge1 : q11EdgeS004G006082P04AtanP6 = N3.frac (9141432504849689984803349234759412465945594402404104989651037676813407482162934666110612177975742498522126763350354722304931640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_34b1242e1842a08b
  have hBridge2 : q11EdgeS004G006082P04AtanP5 = N3.frac (1999149230857979319205210919448325627871355609481811733005435696058925546250736353045104146919087253916015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d2c25931eb7a0ca5
  have hBridge3 : q11EdgeS004G006082P04AtanDown = N3.frac (-67621456595) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-67621456595 : Int) * (-67621456595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4572661392029468994025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082P04AtanDown * q11EdgeS004G006082P04AtanDown) = N3.frac (4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P04AtanDown ^ 2) = (q11EdgeS004G006082P04AtanDown * q11EdgeS004G006082P04AtanDown) := pow_two q11EdgeS004G006082P04AtanDown
  have hBridge10 : (q11EdgeS004G006082P04AtanDown ^ 2) = N3.frac (4572661392029468994025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1999149230857979319205210919448325627871355609481811733005435696058925546250736353045104146919087253916015625 : Int) * (4572661392029468994025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (9141432504849689984803349234759412465945594402404104989651037676813407482162934666110612177975742498522126763350354722304931640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P04AtanP5 * (q11EdgeS004G006082P04AtanDown ^ 2)) = N3.frac (9141432504849689984803349234759412465945594402404104989651037676813407482162934666110612177975742498522126763350354722304931640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9141432504849689984803349234759412465945594402404104989651037676813407482162934666110612177975742498522126763350354722304931640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (9141432504849689984803349234759412465945594402404104989651037676813407482162934666110612177975742498522126763350354722304931640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P04AtanP5 * (q11EdgeS004G006082P04AtanDown ^ 2)) = q11EdgeS004G006082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P04AtanDown ^ 2) 5 q11EdgeS004G006082P04AtanP5 q11EdgeS004G006082P04AtanP6 q11EdgeS004G006082P04AtanP5_exact hBridge19
def q11EdgeS004G006082P04AtanSeries : QI := ⟨((-24667301174839084665470530521851453052000251545141921743333205944886753048974195687272796459892678643973029809878128747237159642937804843150395340789633109115 : Rat) / (117 * 2 ^ 520)), ((-24667301174473828958257895260101916657568433086987979755086709074641545949507794925576388438014384469962181735680875115500716718349762050464079374028426064773 : Rat) / (117 * 2 ^ 520))⟩
def q11EdgeS004G006082P04AtanShifted : QI := ⟨((77023148334838497958267261391074663683795098428459585541536637260321166826734366339259713641498689214793548308131203567756812195814218950454134314136405705531444005713949769 : Rat) / (55789947509765625 * 2 ^ 520)), ((15404629667002533090380700081413477912574435988840206168085231851488175022023735686413760116653758634304307673899642805836768051994383365942409161397836872689410633099179403 : Rat) / (11157989501953125 * 2 ^ 520))⟩
def q11EdgeS004G006082P04AtanPositive : QI := ⟨((44754780666661095299159478172782362235294220670723239436818098867141999404430034839842359228021273447479268497523352244579411728420505193556561674910253891319641106464836213 : Rat) / (11157989501953125 * 2 ^ 520)), ((223773903333479643990391096632714158552527042855679715235003384131297301756458349017189002217324838501427689050989098650290721061367535167810915914943719591981913286426020791 : Rat) / (55789947509765625 * 2 ^ 520))⟩
def q11EdgeS004G006082P04AtanValue : QI := ⟨((321214820235 : Rat) / 274877906944), ((642429640471 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_c895926141865ff0 : q11EdgeS004G006082P04AtanSeries.lo = N3.frac (-24667301174839084665470530521851453052000251545141921743333205944886753048974195687272796459892678643973029809878128747237159642937804843150395340789633109115) (((117 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3f554c695e2de3b0 : q11EdgeS004G006082P04AtanSeries.hi = N3.frac (-24667301174473828958257895260101916657568433086987979755086709074641545949507794925576388438014384469962181735680875115500716718349762050464079374028426064773) (((117 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P04AtanSeries_exact : atser q11EdgeS004G006082P04AtanRatio = q11EdgeS004G006082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G006082P04AtanRatio q11EdgeS004G006082P04AtanDown q11EdgeS004G006082P04AtanUp q11EdgeS004G006082P04AtanH0 q11EdgeS004G006082P04AtanP6 q11EdgeS004G006082P04AtanSeries
    q11EdgeS004G006082P04AtanDown_exact q11EdgeS004G006082P04AtanUp_exact q11EdgeS004G006082P04AtanH0_exact q11EdgeS004G006082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P04AtanDown = N3.frac (-67621456595) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G006082P04AtanUp = N3.frac (-33810728297) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G006082P04AtanH0 = N3.frac (23211013785438179718108544203702750943994930179426340016464194138300653214056149752342860300984666455001641905285453651309) (((9 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c1ecc80b7b6ddc29
  have hBridge7 : q11EdgeS004G006082P04AtanP6 = N3.frac (9141432504849689984803349234759412465945594402404104989651037676813407482162934666110612177975742498522126763350354722304931640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_34b1242e1842a08b
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-67621456595 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67621456594 rfl
  have hBridge11 : q11EdgeS004G006082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((9 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt14 : (((9 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt15 : (-67621456595 : Int) * (23211013785438179718108544203702750943994930179426340016464194138300653214056149752342860300984666455001641905285453651309 : Int) * (((9 * 2 ^ 440 : Nat) : Int) : Int) = (-1569562561217954512863886257369324411241448447028133813423045089294751048374445174370872727401183258447446048751993405166875808432855 : Int) * 1099511627776 * ((9 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G006082P04AtanDown * q11EdgeS004G006082P04AtanH0) = N3.frac (-1569562561217954512863886257369324411241448447028133813423045089294751048374445174370872727401183258447446048751993405166875808432855) (((9 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G006082P04AtanDown) = N3.frac (67621456595) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-67621456595) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (67621456595 : Int) * (9141432504849689984803349234759412465945594402404104989651037676813407482162934666110612177975742498522126763350354722304931640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (618156981342815438306585889888910075333641927513644149207510568459347471969129123242219578861865086326710846574983848632196213290965576171875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G006082P04AtanDown) * q11EdgeS004G006082P04AtanP6) = N3.frac (618156981342815438306585889888910075333641927513644149207510568459347471969129123242219578861865086326710846574983848632196213290965576171875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (618156981342815438306585889888910075333641927513644149207510568459347471969129123242219578861865086326710846574983848632196213290965576171875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (618156981342815438306585889888910075333641927513644149207510568459347471969129123242219578861865086326710846574983848632196213290965576171875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G006082P04AtanDown) * q11EdgeS004G006082P04AtanP6) / (13 : Rat)) = N3.frac (618156981342815438306585889888910075333641927513644149207510568459347471969129123242219578861865086326710846574983848632196213290965576171875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((9 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt33 : ((-1569562561217954512863886257369324411241448447028133813423045089294751048374445174370872727401183258447446048751993405166875808432855 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (618156981342815438306585889888910075333641927513644149207510568459347471969129123242219578861865086326710846574983848632196213290965576171875 : Int) * ((9 * 2 ^ 440 : Nat) : Int)) * (((117 * 2 ^ 520 : Nat) : Int) : Int) = (-24667301174839084665470530521851453052000251545141921743333205944886753048974195687272796459892678643973029809878128747237159642937804843150395340789633109115 : Int) * ((9 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G006082P04AtanDown * q11EdgeS004G006082P04AtanH0) - (((-q11EdgeS004G006082P04AtanDown) * q11EdgeS004G006082P04AtanP6) / (13 : Rat))) = N3.frac (-24667301174839084665470530521851453052000251545141921743333205944886753048974195687272796459892678643973029809878128747237159642937804843150395340789633109115) (((117 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((9 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt38 : ((-1569562561217954512863886257369324411241448447028133813423045089294751048374445174370872727401183258447446048751993405166875808432855 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (618156981342815438306585889888910075333641927513644149207510568459347471969129123242219578861865086326710846574983848632196213290965576171875 : Int) * ((9 * 2 ^ 440 : Nat) : Int)) * (((117 * 2 ^ 520 : Nat) : Int) : Int) = (-24667301174839073538644866351173563533454233544760565737778510699292067313783963419018301015568460284020610296306574866441921293228529463618556103409262015365 : Int) * ((9 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G006082P04AtanDown * q11EdgeS004G006082P04AtanH0) + (((-q11EdgeS004G006082P04AtanDown) * q11EdgeS004G006082P04AtanP6) / (13 : Rat))) = N3.frac (-24667301174839073538644866351173563533454233544760565737778510699292067313783963419018301015568460284020610296306574866441921293228529463618556103409262015365) (((117 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-33810728297 : Int) * 1099511627776 - (-67621456595 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G006082P04AtanUp - q11EdgeS004G006082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt48 : ((-24667301174839073538644866351173563533454233544760565737778510699292067313783963419018301015568460284020610296306574866441921293228529463618556103409262015365 : Int) * 1099511627776 + (1 : Int) * ((117 * 2 ^ 520 : Nat) : Int)) * (((117 * 2 ^ 520 : Nat) : Int) : Int) = (-24667301174473828958257895260101916657568433086987979755086709074641545949507794925576388438014384469962181735680875115500716718349762050464079374028426064773 : Int) * ((117 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G006082P04AtanDown * q11EdgeS004G006082P04AtanH0) + (((-q11EdgeS004G006082P04AtanDown) * q11EdgeS004G006082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G006082P04AtanUp - q11EdgeS004G006082P04AtanDown)) = N3.frac (-24667301174473828958257895260101916657568433086987979755086709074641545949507794925576388438014384469962181735680875115500716718349762050464079374028426064773) (((117 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G006082P04AtanSeries.lo = N3.frac (-24667301174839084665470530521851453052000251545141921743333205944886753048974195687272796459892678643973029809878128747237159642937804843150395340789633109115) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c895926141865ff0
  have hBridge53 : q11EdgeS004G006082P04AtanSeries.hi = N3.frac (-24667301174473828958257895260101916657568433086987979755086709074641545949507794925576388438014384469962181735680875115500716718349762050464079374028426064773) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f554c695e2de3b0
  have hInt54 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt55 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt56 : (-24667301174839084665470530521851453052000251545141921743333205944886753048974195687272796459892678643973029809878128747237159642937804843150395340789633109115 : Int) * ((117 * 2 ^ 520 : Nat) : Int) = (-24667301174839084665470530521851453052000251545141921743333205944886753048974195687272796459892678643973029809878128747237159642937804843150395340789633109115 : Int) * ((117 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G006082P04AtanDown * q11EdgeS004G006082P04AtanH0) - (((-q11EdgeS004G006082P04AtanDown) * q11EdgeS004G006082P04AtanP6) / (13 : Rat))) = q11EdgeS004G006082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt59 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt60 : (-24667301174473828958257895260101916657568433086987979755086709074641545949507794925576388438014384469962181735680875115500716718349762050464079374028426064773 : Int) * ((117 * 2 ^ 520 : Nat) : Int) = (-24667301174473828958257895260101916657568433086987979755086709074641545949507794925576388438014384469962181735680875115500716718349762050464079374028426064773 : Int) * ((117 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G006082P04AtanDown * q11EdgeS004G006082P04AtanH0) + (((-q11EdgeS004G006082P04AtanDown) * q11EdgeS004G006082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G006082P04AtanUp - q11EdgeS004G006082P04AtanDown)) = q11EdgeS004G006082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_0dfefc0c253d6f59 : q11EdgeS004G006082P04AtanShifted.lo = N3.frac (77023148334838497958267261391074663683795098428459585541536637260321166826734366339259713641498689214793548308131203567756812195814218950454134314136405705531444005713949769) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d5f5e8434e332b11 : q11EdgeS004G006082P04AtanShifted.hi = N3.frac (15404629667002533090380700081413477912574435988840206168085231851488175022023735686413760116653758634304307673899642805836768051994383365942409161397836872689410633099179403) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P04AtanShifted_exact : atanS q11EdgeS004G006082P04AtanReduced = q11EdgeS004G006082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G006082P04AtanReduced q11EdgeS004G006082P04AtanRatio q11EdgeS004G006082P04AtanIndex q11EdgeS004G006082P04AtanSeries q11EdgeS004G006082P04AtanShifted
    q11EdgeS004G006082P04AtanIndex_exact q11EdgeS004G006082P04AtanRatio_exact q11EdgeS004G006082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G006082P04AtanSeries.lo = N3.frac (-24667301174839084665470530521851453052000251545141921743333205944886753048974195687272796459892678643973029809878128747237159642937804843150395340789633109115) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c895926141865ff0
  have hBridge9 : q11EdgeS004G006082P04AtanSeries.hi = N3.frac (-24667301174473828958257895260101916657568433086987979755086709074641545949507794925576388438014384469962181735680875115500716718349762050464079374028426064773) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f554c695e2de3b0
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt12 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt13 : ((463647609000806116214 : Int) * ((117 * 2 ^ 520 : Nat) : Int) + (-24667301174839084665470530521851453052000251545141921743333205944886753048974195687272796459892678643973029809878128747237159642937804843150395340789633109115 : Int) * 1000000000000000000000) * (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) = (77023148334838497958267261391074663683795098428459585541536637260321166826734366339259713641498689214793548308131203567756812195814218950454134314136405705531444005713949769 : Int) * 1000000000000000000000 * ((117 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G006082P04AtanSeries.lo) = N3.frac (77023148334838497958267261391074663683795098428459585541536637260321166826734366339259713641498689214793548308131203567756812195814218950454134314136405705531444005713949769) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt17 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt18 : ((463647609000806116215 : Int) * ((117 * 2 ^ 520 : Nat) : Int) + (-24667301174473828958257895260101916657568433086987979755086709074641545949507794925576388438014384469962181735680875115500716718349762050464079374028426064773 : Int) * 1000000000000000000000) * (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) = (15404629667002533090380700081413477912574435988840206168085231851488175022023735686413760116653758634304307673899642805836768051994383365942409161397836872689410633099179403 : Int) * 1000000000000000000000 * ((117 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G006082P04AtanSeries.hi) = N3.frac (15404629667002533090380700081413477912574435988840206168085231851488175022023735686413760116653758634304307673899642805836768051994383365942409161397836872689410633099179403) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G006082P04AtanShifted.lo = N3.frac (77023148334838497958267261391074663683795098428459585541536637260321166826734366339259713641498689214793548308131203567756812195814218950454134314136405705531444005713949769) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0dfefc0c253d6f59
  have hBridge21 : q11EdgeS004G006082P04AtanShifted.hi = N3.frac (15404629667002533090380700081413477912574435988840206168085231851488175022023735686413760116653758634304307673899642805836768051994383365942409161397836872689410633099179403) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d5f5e8434e332b11
  have hInt22 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt23 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt24 : (77023148334838497958267261391074663683795098428459585541536637260321166826734366339259713641498689214793548308131203567756812195814218950454134314136405705531444005713949769 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) = (77023148334838497958267261391074663683795098428459585541536637260321166826734366339259713641498689214793548308131203567756812195814218950454134314136405705531444005713949769 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G006082P04AtanSeries.lo) = q11EdgeS004G006082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt27 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt28 : (15404629667002533090380700081413477912574435988840206168085231851488175022023735686413760116653758634304307673899642805836768051994383365942409161397836872689410633099179403 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) = (15404629667002533090380700081413477912574435988840206168085231851488175022023735686413760116653758634304307673899642805836768051994383365942409161397836872689410633099179403 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G006082P04AtanSeries.hi) = q11EdgeS004G006082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G006082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_282b3c61e0543dc1 : q11EdgeS004G006082P04AtanPositive.lo = N3.frac (44754780666661095299159478172782362235294220670723239436818098867141999404430034839842359228021273447479268497523352244579411728420505193556561674910253891319641106464836213) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eb793e6caf951f70 : q11EdgeS004G006082P04AtanPositive.hi = N3.frac (223773903333479643990391096632714158552527042855679715235003384131297301756458349017189002217324838501427689050989098650290721061367535167810915914943719591981913286426020791) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P04AtanPositive_exact : atanP q11EdgeS004G006082P04AtanMagnitude = q11EdgeS004G006082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G006082P04AtanMagnitude q11EdgeS004G006082P04AtanReduced q11EdgeS004G006082P04AtanShifted q11EdgeS004G006082P04AtanPositive
    q11EdgeS004G006082P04AtanReduced_exact q11EdgeS004G006082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P04AtanMagnitude = N3.frac (1973684936654081360411) (839638707675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (839638707675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 839638707674999999999 rfl
  have hInt7 : (1 : Int) * 839638707675000000000 < (1973684936654081360411 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134046228979081360410 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G006082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G006082P04AtanShifted.lo = N3.frac (77023148334838497958267261391074663683795098428459585541536637260321166826734366339259713641498689214793548308131203567756812195814218950454134314136405705531444005713949769) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0dfefc0c253d6f59
  have hBridge24 : q11EdgeS004G006082P04AtanShifted.hi = N3.frac (15404629667002533090380700081413477912574435988840206168085231851488175022023735686413760116653758634304307673899642805836768051994383365942409161397836872689410633099179403) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d5f5e8434e332b11
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt32 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt33 : ((157079632679489661923 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) - (15404629667002533090380700081413477912574435988840206168085231851488175022023735686413760116653758634304307673899642805836768051994383365942409161397836872689410633099179403 : Int) * 100000000000000000000) * (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) = (44754780666661095299159478172782362235294220670723239436818098867141999404430034839842359228021273447479268497523352244579411728420505193556561674910253891319641106464836213 : Int) * 100000000000000000000 * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G006082P04AtanShifted.hi) = N3.frac (44754780666661095299159478172782362235294220670723239436818098867141999404430034839842359228021273447479268497523352244579411728420505193556561674910253891319641106464836213) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt42 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt43 : ((314159265358979323847 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) - (77023148334838497958267261391074663683795098428459585541536637260321166826734366339259713641498689214793548308131203567756812195814218950454134314136405705531444005713949769 : Int) * 200000000000000000000) * (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) = (223773903333479643990391096632714158552527042855679715235003384131297301756458349017189002217324838501427689050989098650290721061367535167810915914943719591981913286426020791 : Int) * 200000000000000000000 * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G006082P04AtanShifted.lo) = N3.frac (223773903333479643990391096632714158552527042855679715235003384131297301756458349017189002217324838501427689050989098650290721061367535167810915914943719591981913286426020791) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G006082P04AtanPositive.lo = N3.frac (44754780666661095299159478172782362235294220670723239436818098867141999404430034839842359228021273447479268497523352244579411728420505193556561674910253891319641106464836213) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_282b3c61e0543dc1
  have hBridge46 : q11EdgeS004G006082P04AtanPositive.hi = N3.frac (223773903333479643990391096632714158552527042855679715235003384131297301756458349017189002217324838501427689050989098650290721061367535167810915914943719591981913286426020791) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb793e6caf951f70
  have hInt47 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt48 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt49 : (44754780666661095299159478172782362235294220670723239436818098867141999404430034839842359228021273447479268497523352244579411728420505193556561674910253891319641106464836213 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) = (44754780666661095299159478172782362235294220670723239436818098867141999404430034839842359228021273447479268497523352244579411728420505193556561674910253891319641106464836213 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G006082P04AtanShifted.hi) = q11EdgeS004G006082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt52 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt53 : (223773903333479643990391096632714158552527042855679715235003384131297301756458349017189002217324838501427689050989098650290721061367535167810915914943719591981913286426020791 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) = (223773903333479643990391096632714158552527042855679715235003384131297301756458349017189002217324838501427689050989098650290721061367535167810915914943719591981913286426020791 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G006082P04AtanShifted.lo) = q11EdgeS004G006082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G006082P04AtanValue_exact : atanI q11EdgeS004G006082P04AtanArgument = q11EdgeS004G006082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G006082P04AtanArgument q11EdgeS004G006082P04AtanMagnitude q11EdgeS004G006082P04AtanPositive q11EdgeS004G006082P04AtanValue
    q11EdgeS004G006082P04AtanMagnitude_exact q11EdgeS004G006082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P04AtanArgument = N3.frac (1973684936654081360411) (839638707675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (839638707675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 839638707674999999999 rfl
  have hInt7 : (0 : Int) * 839638707675000000000 ≤ (1973684936654081360411 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1973684936654081360411 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G006082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G006082P04AtanPositive.lo = N3.frac (44754780666661095299159478172782362235294220670723239436818098867141999404430034839842359228021273447479268497523352244579411728420505193556561674910253891319641106464836213) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_282b3c61e0543dc1
  have hBridge10 : q11EdgeS004G006082P04AtanPositive.hi = N3.frac (223773903333479643990391096632714158552527042855679715235003384131297301756458349017189002217324838501427689050989098650290721061367535167810915914943719591981913286426020791) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb793e6caf951f70
  have hInt11 : 0 < ((11157989501953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt12 : (1284859280940 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) ≤ (44754780666661095299159478172782362235294220670723239436818098867141999404430034839842359228021273447479268497523352244579411728420505193556561674910253891319641106464836213 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1315294437025342848487223706367303303183107402455001557865606722342833907678029436282178135070968322433245349101037026041280244094206431037387121763541689273781460861452288 rfl
  have hInt13 : (44754780666661095299159478172782362235294220670723239436818098867141999404430034839842359228021273447479268497523352244579411728420505193556561674910253891319641106464836213 : Int) * 1099511627776 < ((1284859280940 : Int)+1) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 36983375675359517030667095746515606777751604536248856479088902284381931510256662855852081945142110316232128855191415804766561657492652667686556651032157510726218539138547711 rfl
  have hBridge14 : (rdn q11EdgeS004G006082P04AtanPositive.lo) = N3.frac (1284859280940) 1099511627776 := root129_rdn_cert (1284859280940 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((55789947509765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt16 : ((1284859280942 : Int)-1) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) < (223773903333479643990391096632714158552527042855679715235003384131297301756458349017189002217324838501427689050989098650290721061367535167810915914943719591981913286426020791 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6582307109595524466535002724490414858079620423146019530852818917822829786407047347820480163675588201541620487576900728475638755056843351249734961491299509155845314829090815 rfl
  have hInt17 : (223773903333479643990391096632714158552527042855679715235003384131297301756458349017189002217324838501427689050989098650290721061367535167810915914943719591981913286426020791 : Int) * 1099511627776 ≤ (1284859280942 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 184911043452328774929236594539924135546593939270373270653919726115800997303266414112850820237389804991785250533885363425563570752877452142369983902487196490844154685170909184 rfl
  have hBridge18 : (rup q11EdgeS004G006082P04AtanPositive.hi) = N3.frac (1284859280942) 1099511627776 := root129_rup_cert (1284859280942 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G006082P04AtanValue.lo = N3.frac (321214820235) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G006082P04AtanValue.hi = N3.frac (642429640471) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1284859280940 : Int) * 274877906944 = (321214820235 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G006082P04AtanPositive.lo) = q11EdgeS004G006082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1284859280942 : Int) * 549755813888 = (642429640471 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G006082P04AtanPositive.hi) = q11EdgeS004G006082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G006082P04 : EV := ⟨⟨((-36347171889 : Rat) / 549755813888), ((-72694343773 : Rat) / 1099511627776)⟩, ⟨((502909984881 : Rat) / 1099511627776), ((1005819969765 : Rat) / 2199023255552)⟩, ⟨((321214820235 : Rat) / 274877906944), ((642429640471 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G006082P04AtU_exact : edge q11EdgeS004G006082P04U q11EdgeS004G006082Y = q11EdgeS004G006082P04 := by
  refine q11Edge082_exact q11EdgeS004G006082P04U q11EdgeS004G006082Y q11EdgeS004G006082P04LogArgument q11EdgeS004G006082P04AtanArgument q11EdgeS004G006082P04LogValue q11EdgeS004G006082P04AtanValue q11EdgeS004G006082P04
    q11EdgeS004G006082P04LogArgument_exact q11EdgeS004G006082P04AtanArgument_exact q11EdgeS004G006082P04LogValue_exact q11EdgeS004G006082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P04U = N3.frac (1973684936654081360411) (1357548392963695445000) := rfl
  have hBridge5 : q11EdgeS004G006082Y = N3.frac (167927741535000000) (271509678592739089) := rfl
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
  have hInt17 : 0 < (1357548392963695445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1357548392963695444999 rfl
  have hInt18 : (0 : Int) * 1357548392963695445000 ≤ (1973684936654081360411 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1973684936654081360411 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G006082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (271509678592739089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 271509678592739088 rfl
  have hInt22 : (0 : Int) * 271509678592739089 ≤ (167927741535000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167927741535000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G006082P04LogValue.lo = N3.frac (502909984881) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G006082P04LogValue.hi = N3.frac (1005819969765) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (502909984881 : Int) * (1099511627776 : Int) = (502909984881 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P04LogValue.lo) = N3.frac (502909984881) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1005819969765 : Int) * (2199023255552 : Int) = (1005819969765 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P04LogValue.hi) = N3.frac (1005819969765) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G006082P04AtanValue.lo = N3.frac (321214820235) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G006082P04AtanValue.hi = N3.frac (642429640471) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((502909984881 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-596601642895 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P04LogValue.lo) - (1 : Rat)) = N3.frac (-596601642895) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (298528048666441136720853336064000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1973684936654081360411 : Int) * (-596601642895 : Int) * (298528048666441136720853336064000 : Int) = (-235500735152987788785639842485969 : Int) * 1357548392963695445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P04LogValue.lo) - (1 : Rat))) = N3.frac (-235500735152987788785639842485969) (298528048666441136720853336064000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1166125190103285690315833344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (167927741535000000 : Int) * (321214820235 : Int) * (1166125190103285690315833344 : Int) = (842826239213040124386328125 : Int) * 271509678592739089 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G006082Y * q11EdgeS004G006082P04AtanValue.lo) = N3.frac (842826239213040124386328125) (1166125190103285690315833344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (298528048666441136720853336064000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1166125190103285690315833344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (298528048666441136720853336064000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-235500735152987788785639842485969 : Int) * 1166125190103285690315833344 + (842826239213040124386328125 : Int) * 298528048666441136720853336064000) * (298528048666441136720853336064000 : Int) = (-19737217914449516942739842485969 : Int) * 298528048666441136720853336064000 * 1166125190103285690315833344 := rfl
  have hBridge57 : ((q11EdgeS004G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P04AtanValue.lo)) = N3.frac (-19737217914449516942739842485969) (298528048666441136720853336064000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1005819969765 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1193203285787 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1193203285787) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2985280486664411367208533360640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1973684936654081360411 : Int) * (-1193203285787 : Int) * (2985280486664411367208533360640000 : Int) = (-2355007351523956833046436180778457 : Int) * 1357548392963695445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P04LogValue.hi) - (1 : Rat))) = N3.frac (-2355007351523956833046436180778457) (2985280486664411367208533360640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2332250380206571380631666688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (167927741535000000 : Int) * (642429640471 : Int) * (2332250380206571380631666688 : Int) = (1685652478428704119734140625 : Int) * 271509678592739089 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G006082Y * q11EdgeS004G006082P04AtanValue.hi) = N3.frac (1685652478428704119734140625) (2332250380206571380631666688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2985280486664411367208533360640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2332250380206571380631666688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2985280486664411367208533360640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2355007351523956833046436180778457 : Int) * 2332250380206571380631666688 + (1685652478428704119734140625 : Int) * 2985280486664411367208533360640000) * (2985280486664411367208533360640000 : Int) = (-197372179135215559786736180778457 : Int) * 2985280486664411367208533360640000 * 2332250380206571380631666688 := rfl
  have hBridge77 : ((q11EdgeS004G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P04AtanValue.hi)) = N3.frac (-197372179135215559786736180778457) (2985280486664411367208533360640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (298528048666441136720853336064000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-72694343778 : Int) * 298528048666441136720853336064000 ≤ (-19737217914449516942739842485969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 247770159898036836316963779117056 rfl
  have hInt80 : (-19737217914449516942739842485969 : Int) * 1099511627776 < ((-72694343778 : Int)+1) * 298528048666441136720853336064000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50757888768404300403889556946943 rfl
  have hBridge81 : (rdn ((q11EdgeS004G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P04AtanValue.lo))) = N3.frac (-72694343778) 1099511627776 := root129_rdn_cert (-72694343778 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2985280486664411367208533360640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-72694343773 : Int)-1) * 2985280486664411367208533360640000 < (-197372179135215559786736180778457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 739618353453129322717021751738367 rfl
  have hInt84 : (-197372179135215559786736180778457 : Int) * 1099511627776 ≤ (-72694343773 : Int) * 2985280486664411367208533360640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2245662133211282044491511608901632 rfl
  have hBridge85 : (rup ((q11EdgeS004G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P04AtanValue.hi))) = N3.frac (-72694343773) 1099511627776 := root129_rup_cert (-72694343773 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G006082P04.g.lo = N3.frac (-36347171889) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-72694343778 : Int) * 549755813888 = (-36347171889 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P04AtanValue.lo))) = q11EdgeS004G006082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G006082P04.g.hi = N3.frac (-72694343773) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-72694343773 : Int) * 1099511627776 = (-72694343773 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P04AtanValue.hi))) = q11EdgeS004G006082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G006082P04.l.lo = N3.frac (502909984881) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (502909984881 : Int) * 1099511627776 = (502909984881 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P04LogValue.lo) = q11EdgeS004G006082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G006082P04.l.hi = N3.frac (1005819969765) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1005819969765 : Int) * 2199023255552 = (1005819969765 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P04LogValue.hi) = q11EdgeS004G006082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G006082P04.a.lo = N3.frac (321214820235) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (321214820235 : Int) * 274877906944 = (321214820235 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G006082P04AtanValue.lo = q11EdgeS004G006082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G006082P04.a.hi = N3.frac (642429640471) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (642429640471 : Int) * 549755813888 = (642429640471 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G006082P04AtanValue.hi = q11EdgeS004G006082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G006082P04_exact : edge (q11EdgeS004G006082X - pinnedEdge 4) q11EdgeS004G006082Y = q11EdgeS004G006082P04 := by
  rw [q11EdgeS004G006082P04U_exact]
  exact q11EdgeS004G006082P04AtU_exact

end Li2Lean.P0.Q11Data
end
