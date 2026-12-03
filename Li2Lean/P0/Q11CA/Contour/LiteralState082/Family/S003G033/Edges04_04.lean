/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G033.Coordinates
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
def q11EdgeS003G033082P04U : Rat := ((2021583679342846119811 : Rat) / 1304339391976398445000)
def q11EdgeS003G033082P04LogArgument : Rat := ((4443002079414648138334960791207458566675721 : Rat) / 1701301249461360788202647913398418025000000)
def q11EdgeS003G033082P04AtanArgument : Rat := ((2021583679342846119811 : Rat) / 596826194825000000000)
theorem q11EdgeS003G033082P04U_exact : q11EdgeS003G033082X - pinnedEdge 4 = q11EdgeS003G033082P04U := by
  have hBridge1 : q11EdgeS003G033082X = N3.frac (2999838223325144953561) (1304339391976398445000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2999838223325144953561 : Int) * 32 - (24 : Int) * 1304339391976398445000) * (1304339391976398445000 : Int) = (2021583679342846119811 : Int) * 1304339391976398445000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G033082X - pinnedEdge 4) = N3.frac (2021583679342846119811) (1304339391976398445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G033082P04U = N3.frac (2021583679342846119811) (1304339391976398445000) := rfl
  have hInt9 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2021583679342846119811 : Int) * 1304339391976398445000 = (2021583679342846119811 : Int) * 1304339391976398445000 := rfl
  have hBridge12 : (q11EdgeS003G033082X - pinnedEdge 4) = q11EdgeS003G033082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G033082P04LogArgument_exact : q11EdgeS003G033082P04U ^ 2 + q11EdgeS003G033082Y ^ 2 = q11EdgeS003G033082P04LogArgument := by
  have hBridge1 : q11EdgeS003G033082P04U = N3.frac (2021583679342846119811) (1304339391976398445000) := rfl
  have hInt2 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2021583679342846119811 : Int) * (2021583679342846119811 : Int) * (1701301249461360788202647913398418025000000 : Int) = (4086800572585359281554335791207458566675721 : Int) * 1304339391976398445000 * 1304339391976398445000 := rfl
  have hBridge6 : (q11EdgeS003G033082P04U * q11EdgeS003G033082P04U) = N3.frac (4086800572585359281554335791207458566675721) (1701301249461360788202647913398418025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P04U ^ 2) = (q11EdgeS003G033082P04U * q11EdgeS003G033082P04U) := pow_two q11EdgeS003G033082P04U
  have hBridge8 : (q11EdgeS003G033082P04U ^ 2) = N3.frac (4086800572585359281554335791207458566675721) (1701301249461360788202647913398418025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082Y = N3.frac (119365238965000000) (260867878395279689) := rfl
  have hInt10 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68052049978454431528105916535936721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (119365238965000000 : Int) * (119365238965000000 : Int) * (68052049978454431528105916535936721 : Int) = (14248060273171554271225000000000000 : Int) * 260867878395279689 * 260867878395279689 := rfl
  have hBridge14 : (q11EdgeS003G033082Y * q11EdgeS003G033082Y) = N3.frac (14248060273171554271225000000000000) (68052049978454431528105916535936721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G033082Y ^ 2) = (q11EdgeS003G033082Y * q11EdgeS003G033082Y) := pow_two q11EdgeS003G033082Y
  have hBridge16 : (q11EdgeS003G033082Y ^ 2) = N3.frac (14248060273171554271225000000000000) (68052049978454431528105916535936721) := hBridge15.trans hBridge14
  have hInt17 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68052049978454431528105916535936721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4086800572585359281554335791207458566675721 : Int) * 68052049978454431528105916535936721 + (14248060273171554271225000000000000 : Int) * 1701301249461360788202647913398418025000000) * (1701301249461360788202647913398418025000000 : Int) = (4443002079414648138334960791207458566675721 : Int) * 1701301249461360788202647913398418025000000 * 68052049978454431528105916535936721 := rfl
  have hBridge21 : ((q11EdgeS003G033082P04U ^ 2) + (q11EdgeS003G033082Y ^ 2)) = N3.frac (4443002079414648138334960791207458566675721) (1701301249461360788202647913398418025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G033082P04LogArgument = N3.frac (4443002079414648138334960791207458566675721) (1701301249461360788202647913398418025000000) := rfl
  have hInt23 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4443002079414648138334960791207458566675721 : Int) * 1701301249461360788202647913398418025000000 = (4443002079414648138334960791207458566675721 : Int) * 1701301249461360788202647913398418025000000 := rfl
  have hBridge26 : ((q11EdgeS003G033082P04U ^ 2) + (q11EdgeS003G033082Y ^ 2)) = q11EdgeS003G033082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G033082P04AtanArgument_exact : q11EdgeS003G033082P04U / q11EdgeS003G033082Y = q11EdgeS003G033082P04AtanArgument := by
  have hBridge1 : q11EdgeS003G033082P04U = N3.frac (2021583679342846119811) (1304339391976398445000) := rfl
  have hBridge2 : q11EdgeS003G033082Y = N3.frac (119365238965000000) (260867878395279689) := rfl
  have hInt3 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (119365238965000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2021583679342846119811 : Int) * 260867878395279689 * (596826194825000000000 : Int) = (2021583679342846119811 : Int) * 1304339391976398445000 * (119365238965000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G033082P04U / q11EdgeS003G033082Y) = N3.frac (2021583679342846119811) (596826194825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G033082P04AtanArgument = N3.frac (2021583679342846119811) (596826194825000000000) := rfl
  have hInt10 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2021583679342846119811 : Int) * 596826194825000000000 = (2021583679342846119811 : Int) * 596826194825000000000 := rfl
  have hBridge13 : (q11EdgeS003G033082P04U / q11EdgeS003G033082Y) = q11EdgeS003G033082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G033082P04LogK : Int := 1
def q11EdgeS003G033082P04LogDown : Rat := ((1435704714287 : Rat) / 1099511627776)
def q11EdgeS003G033082P04LogUp : Rat := ((89731544643 : Rat) / 68719476736)
def q11EdgeS003G033082P04LogY : Rat := ((336193086511 : Rat) / 2535216342063)
theorem q11EdgeS003G033082P04LogK_exact : logRed q11EdgeS003G033082P04LogArgument = q11EdgeS003G033082P04LogK := by
  have hBridge1 : q11EdgeS003G033082P04LogArgument = N3.frac (4443002079414648138334960791207458566675721) (1701301249461360788202647913398418025000000) := rfl
  have hInt2 : (1701301249461360788202647913398418025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (740368728500415741216176986975158186954681 : Int) * 4443002079414648138334960791207458566675721 + (-1933496375966562752778548684026231034292266 : Int) * 1701301249461360788202647913398418025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G033082P04LogArgument.num = (4443002079414648138334960791207458566675721 : Int) ∧ q11EdgeS003G033082P04LogArgument.den = (1701301249461360788202647913398418025000000 : Nat) := N3.canonical hInt2 (740368728500415741216176986975158186954681) (-1933496375966562752778548684026231034292266) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4443002079414648138334960791207458566675721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4443002079414648138334960791207458566675721 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4443002079414648138334960791207458566675721 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1701301249461360788202647913398418025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1701301249461360788202647913398418025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1701301249461360788202647913398418025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3402602498922721576405295826796836050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4443002079414648138334960791207458566675721 : Int) * 1 * (3402602498922721576405295826796836050000000 : Int) = (4443002079414648138334960791207458566675721 : Int) * 1701301249461360788202647913398418025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G033082P04LogArgument / pow2z (1 : Int)) = N3.frac (4443002079414648138334960791207458566675721) (3402602498922721576405295826796836050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3402602498922721576405295826796836050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3402602498922721576405295826796836049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (4443002079414648138334960791207458566675721 : Int) * 3 ≤ (4 : Int) * 3402602498922721576405295826796836050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 281403757446941890616300933564968499972837 rfl
  have hBridge42 : (q11EdgeS003G033082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3402602498922721576405295826796836050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3402602498922721576405295826796836049999999 rfl
  have hInt45 : (2 : Int) * 3402602498922721576405295826796836050000000 ≤ (4443002079414648138334960791207458566675721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6523801240398501262194290720028703600027163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G033082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G033082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G033082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4443002079414648138334960791207458566675721 : Int) - (Nat.log2 1701301249461360788202647913398418025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G033082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G033082P04LogDown_exact : rdn (q11EdgeS003G033082P04LogArgument / pow2z q11EdgeS003G033082P04LogK) = q11EdgeS003G033082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G033082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G033082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G033082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P04LogArgument = N3.frac (4443002079414648138334960791207458566675721) (1701301249461360788202647913398418025000000) := rfl
  have hInt10 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3402602498922721576405295826796836050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4443002079414648138334960791207458566675721 : Int) * 1 * (3402602498922721576405295826796836050000000 : Int) = (4443002079414648138334960791207458566675721 : Int) * 1701301249461360788202647913398418025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P04LogArgument / pow2z q11EdgeS003G033082P04LogK) = N3.frac (4443002079414648138334960791207458566675721) (3402602498922721576405295826796836050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3402602498922721576405295826796836050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1435704714287 : Int) * 3402602498922721576405295826796836050000000 ≤ (4443002079414648138334960791207458566675721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1274389693545280344584697596866179498426496 rfl
  have hInt18 : (4443002079414648138334960791207458566675721 : Int) * 1099511627776 < ((1435704714287 : Int)+1) * 3402602498922721576405295826796836050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2128212805377441231820598229930656551573503 rfl
  have hBridge19 : (rdn (q11EdgeS003G033082P04LogArgument / pow2z q11EdgeS003G033082P04LogK)) = N3.frac (1435704714287) 1099511627776 := root129_rdn_cert (1435704714287 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G033082P04LogDown = N3.frac (1435704714287) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1435704714287 : Int) * 1099511627776 = (1435704714287 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G033082P04LogArgument / pow2z q11EdgeS003G033082P04LogK)) = q11EdgeS003G033082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G033082P04LogUp_exact : rup (q11EdgeS003G033082P04LogArgument / pow2z q11EdgeS003G033082P04LogK) = q11EdgeS003G033082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G033082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G033082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G033082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P04LogArgument = N3.frac (4443002079414648138334960791207458566675721) (1701301249461360788202647913398418025000000) := rfl
  have hInt10 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3402602498922721576405295826796836050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4443002079414648138334960791207458566675721 : Int) * 1 * (3402602498922721576405295826796836050000000 : Int) = (4443002079414648138334960791207458566675721 : Int) * 1701301249461360788202647913398418025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P04LogArgument / pow2z q11EdgeS003G033082P04LogK) = N3.frac (4443002079414648138334960791207458566675721) (3402602498922721576405295826796836050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3402602498922721576405295826796836050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1435704714288 : Int)-1) * 3402602498922721576405295826796836050000000 < (4443002079414648138334960791207458566675721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1274389693545280344584697596866179498426495 rfl
  have hInt18 : (4443002079414648138334960791207458566675721 : Int) * 1099511627776 ≤ (1435704714288 : Int) * 3402602498922721576405295826796836050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2128212805377441231820598229930656551573504 rfl
  have hBridge19 : (rup (q11EdgeS003G033082P04LogArgument / pow2z q11EdgeS003G033082P04LogK)) = N3.frac (1435704714288) 1099511627776 := root129_rup_cert (1435704714288 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G033082P04LogUp = N3.frac (89731544643) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1435704714288 : Int) * 68719476736 = (89731544643 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G033082P04LogArgument / pow2z q11EdgeS003G033082P04LogK)) = q11EdgeS003G033082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G033082P04LogY_exact : logCoordinate q11EdgeS003G033082P04LogDown = q11EdgeS003G033082P04LogY := by
  have hBridge1 : q11EdgeS003G033082P04LogDown = N3.frac (1435704714287) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1435704714287 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (336193086511 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G033082P04LogDown - (1 : Rat)) = N3.frac (336193086511) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1435704714287 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2535216342063 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G033082P04LogDown + (1 : Rat)) = N3.frac (2535216342063) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2535216342063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2535216342063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (336193086511 : Int) * 1099511627776 * (2535216342063 : Int) = (336193086511 : Int) * 1099511627776 * (2535216342063 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G033082P04LogDown - (1 : Rat)) / (q11EdgeS003G033082P04LogDown + (1 : Rat))) = N3.frac (336193086511) (2535216342063) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G033082P04LogDown = ((q11EdgeS003G033082P04LogDown - (1 : Rat)) / (q11EdgeS003G033082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G033082P04LogDown = N3.frac (336193086511) (2535216342063) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G033082P04LogY = N3.frac (336193086511) (2535216342063) := rfl
  have hInt23 : (2535216342063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2535216342063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (336193086511 : Int) * 2535216342063 = (336193086511 : Int) * 2535216342063 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G033082P04LogDown = q11EdgeS003G033082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G033082P04LogH0 : Rat := ((1415973291908641514094054790236663600610397154548625557821469876902468492409467097649147777767768866751003687300653814528010116 : Rat) / 1407633945491538229755073056780847475463546486156102057626785204028355354975803062134705741963619526450763563225971145777858955)
def q11EdgeS003G033082P04LogH1 : Rat := ((73782685460501795934431481944413906486814068875856304172781055128528634389253232719677334693929969241 : Rat) / 219007849172556235729507188162592622634601518883789659404320583743006185816859220008320879220464705195)
def q11EdgeS003G033082P04LogH2 : Rat := ((6901690842988580349453973240712659178297913624050159185979620517940469991456 : Rat) / 34074510743942180490852490663387890131591271548212755887760471253572543070155)
def q11EdgeS003G033082P04LogH3 : Rat := ((153573256354092316912107744205803401386049384716285 : Rat) / 1060301981710456867746523590766751956625608190589999)
def q11EdgeS003G033082P04LogH4 : Rat := ((2656213816090978334275324 : Rat) / 23566846970565426818018553)
def q11EdgeS003G033082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G033082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G033082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G033082P04LogP1 : Rat := ((113025791417792730153121 : Rat) / 6427321901063298223095969)
def q11EdgeS003G033082P04LogP2 : Rat := ((12774829525618388773762869656220581244106040641 : Rat) / 41310466819887929912202217822081245063335384048961)
def q11EdgeS003G033082P04LogP3 : Rat := ((1443885217360404060048874645108184259328751816119182780573100978990561 : Rat) / 265515668134614393435214212961464078947464453622437058865666009768097738209)
def q11EdgeS003G033082P04LogP4 : Rat := ((163196269408611347955371309941542507970654484641154654769423357573894747681023919425543690881 : Rat) / 1706554668877061577113043024643578877672219627665893449903796756439009240131370545519383474445179521)
def q11EdgeS003G033082P04LogP5 : Rat := ((18445387506339614761260071544219481677934623079929283396591656514728441786905681484380831418648505784807770621389601 : Rat) / 10968576198635362829260309533357253055560102489528067981507417174246924843967296588062642145171061245070884908254320616450849)
def q11EdgeS003G033082P04LogP6 : Rat := ((2084804520911901278032591881615370076572244404227581672054629619405037956642660032155334271053104289932783487339630039599099440718527094721 : Rat) / 70498570024970685208852467875045429754453372540933411467533535685650928756098810112850580294072609078590446780140446676348586948597811203781498527681)
theorem q11EdgeS003G033082P04LogH6_exact : hsum (q11EdgeS003G033082P04LogY ^ 2) 6 0 = q11EdgeS003G033082P04LogH6 := by
  have hBridge1 : q11EdgeS003G033082P04LogY = N3.frac (336193086511) (2535216342063) := rfl
  have hInt2 : (2535216342063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2535216342063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6427321901063298223095969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (336193086511 : Int) * (336193086511 : Int) * (6427321901063298223095969 : Int) = (113025791417792730153121 : Int) * 2535216342063 * 2535216342063 := rfl
  have hBridge6 : (q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogY) = N3.frac (113025791417792730153121) (6427321901063298223095969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P04LogY ^ 2) = (q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogY) := pow_two q11EdgeS003G033082P04LogY
  have hBridge8 : (q11EdgeS003G033082P04LogY ^ 2) = N3.frac (113025791417792730153121) (6427321901063298223095969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G033082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G033082P04LogH5_exact : hsum (q11EdgeS003G033082P04LogY ^ 2) 5 1 = q11EdgeS003G033082P04LogH5 := by
  have hBridge1 : q11EdgeS003G033082P04LogY = N3.frac (336193086511) (2535216342063) := rfl
  have hInt2 : (2535216342063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2535216342063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6427321901063298223095969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (336193086511 : Int) * (336193086511 : Int) * (6427321901063298223095969 : Int) = (113025791417792730153121 : Int) * 2535216342063 * 2535216342063 := rfl
  have hBridge6 : (q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogY) = N3.frac (113025791417792730153121) (6427321901063298223095969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P04LogY ^ 2) = (q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogY) := pow_two q11EdgeS003G033082P04LogY
  have hBridge8 : (q11EdgeS003G033082P04LogY ^ 2) = N3.frac (113025791417792730153121) (6427321901063298223095969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6427321901063298223095969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (113025791417792730153121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6427321901063298223095969 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G033082P04LogY ^ 2) * q11EdgeS003G033082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G033082P04LogY ^ 2) * q11EdgeS003G033082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G033082P04LogY ^ 2) * q11EdgeS003G033082P04LogH6)) = q11EdgeS003G033082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P04LogY ^ 2) 5 0 q11EdgeS003G033082P04LogH6 q11EdgeS003G033082P04LogH5 q11EdgeS003G033082P04LogH6_exact hBridge32
theorem q11EdgeS003G033082P04LogH4_exact : hsum (q11EdgeS003G033082P04LogY ^ 2) 4 2 = q11EdgeS003G033082P04LogH4 := by
  have hBridge1 : q11EdgeS003G033082P04LogY = N3.frac (336193086511) (2535216342063) := rfl
  have hInt2 : (2535216342063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2535216342063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6427321901063298223095969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (336193086511 : Int) * (336193086511 : Int) * (6427321901063298223095969 : Int) = (113025791417792730153121 : Int) * 2535216342063 * 2535216342063 := rfl
  have hBridge6 : (q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogY) = N3.frac (113025791417792730153121) (6427321901063298223095969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P04LogY ^ 2) = (q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogY) := pow_two q11EdgeS003G033082P04LogY
  have hBridge8 : (q11EdgeS003G033082P04LogY ^ 2) = N3.frac (113025791417792730153121) (6427321901063298223095969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P04LogH4 = N3.frac (2656213816090978334275324) (23566846970565426818018553) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6427321901063298223095969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70700540911696280454055659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (113025791417792730153121 : Int) * (1 : Int) * (70700540911696280454055659 : Int) = (113025791417792730153121 : Int) * 6427321901063298223095969 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G033082P04LogY ^ 2) * q11EdgeS003G033082P04LogH5) = N3.frac (113025791417792730153121) (70700540911696280454055659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70700540911696280454055659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23566846970565426818018553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70700540911696280454055659 + (113025791417792730153121 : Int) * 9) * (23566846970565426818018553 : Int) = (2656213816090978334275324 : Int) * 9 * 70700540911696280454055659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G033082P04LogY ^ 2) * q11EdgeS003G033082P04LogH5)) = N3.frac (2656213816090978334275324) (23566846970565426818018553) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23566846970565426818018553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23566846970565426818018553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2656213816090978334275324 : Int) * 23566846970565426818018553 = (2656213816090978334275324 : Int) * 23566846970565426818018553 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G033082P04LogY ^ 2) * q11EdgeS003G033082P04LogH5)) = q11EdgeS003G033082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P04LogY ^ 2) 4 1 q11EdgeS003G033082P04LogH5 q11EdgeS003G033082P04LogH4 q11EdgeS003G033082P04LogH5_exact hBridge32
theorem q11EdgeS003G033082P04LogH3_exact : hsum (q11EdgeS003G033082P04LogY ^ 2) 3 3 = q11EdgeS003G033082P04LogH3 := by
  have hBridge1 : q11EdgeS003G033082P04LogY = N3.frac (336193086511) (2535216342063) := rfl
  have hInt2 : (2535216342063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2535216342063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6427321901063298223095969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (336193086511 : Int) * (336193086511 : Int) * (6427321901063298223095969 : Int) = (113025791417792730153121 : Int) * 2535216342063 * 2535216342063 := rfl
  have hBridge6 : (q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogY) = N3.frac (113025791417792730153121) (6427321901063298223095969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P04LogY ^ 2) = (q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogY) := pow_two q11EdgeS003G033082P04LogY
  have hBridge8 : (q11EdgeS003G033082P04LogY ^ 2) = N3.frac (113025791417792730153121) (6427321901063298223095969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P04LogH3 = N3.frac (153573256354092316912107744205803401386049384716285) (1060301981710456867746523590766751956625608190589999) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P04LogH4 = N3.frac (2656213816090978334275324) (23566846970565426818018553) := rfl
  have hInt19 : (6427321901063298223095969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23566846970565426818018553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (151471711672922409678074798680964565232229741512857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (113025791417792730153121 : Int) * (2656213816090978334275324 : Int) * (151471711672922409678074798680964565232229741512857 : Int) = (300220668738558176290420789262690879117091886204 : Int) * 6427321901063298223095969 * 23566846970565426818018553 := rfl
  have hBridge23 : ((q11EdgeS003G033082P04LogY ^ 2) * q11EdgeS003G033082P04LogH4) = N3.frac (300220668738558176290420789262690879117091886204) (151471711672922409678074798680964565232229741512857) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (151471711672922409678074798680964565232229741512857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1060301981710456867746523590766751956625608190589999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 151471711672922409678074798680964565232229741512857 + (300220668738558176290420789262690879117091886204 : Int) * 7) * (1060301981710456867746523590766751956625608190589999 : Int) = (153573256354092316912107744205803401386049384716285 : Int) * 7 * 151471711672922409678074798680964565232229741512857 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G033082P04LogY ^ 2) * q11EdgeS003G033082P04LogH4)) = N3.frac (153573256354092316912107744205803401386049384716285) (1060301981710456867746523590766751956625608190589999) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1060301981710456867746523590766751956625608190589999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1060301981710456867746523590766751956625608190589999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (153573256354092316912107744205803401386049384716285 : Int) * 1060301981710456867746523590766751956625608190589999 = (153573256354092316912107744205803401386049384716285 : Int) * 1060301981710456867746523590766751956625608190589999 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G033082P04LogY ^ 2) * q11EdgeS003G033082P04LogH4)) = q11EdgeS003G033082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P04LogY ^ 2) 3 2 q11EdgeS003G033082P04LogH4 q11EdgeS003G033082P04LogH3 q11EdgeS003G033082P04LogH4_exact hBridge32
theorem q11EdgeS003G033082P04LogH2_exact : hsum (q11EdgeS003G033082P04LogY ^ 2) 2 4 = q11EdgeS003G033082P04LogH2 := by
  have hBridge1 : q11EdgeS003G033082P04LogY = N3.frac (336193086511) (2535216342063) := rfl
  have hInt2 : (2535216342063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2535216342063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6427321901063298223095969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (336193086511 : Int) * (336193086511 : Int) * (6427321901063298223095969 : Int) = (113025791417792730153121 : Int) * 2535216342063 * 2535216342063 := rfl
  have hBridge6 : (q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogY) = N3.frac (113025791417792730153121) (6427321901063298223095969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P04LogY ^ 2) = (q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogY) := pow_two q11EdgeS003G033082P04LogY
  have hBridge8 : (q11EdgeS003G033082P04LogY ^ 2) = N3.frac (113025791417792730153121) (6427321901063298223095969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P04LogH2 = N3.frac (6901690842988580349453973240712659178297913624050159185979620517940469991456) (34074510743942180490852490663387890131591271548212755887760471253572543070155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P04LogH3 = N3.frac (153573256354092316912107744205803401386049384716285) (1060301981710456867746523590766751956625608190589999) := rfl
  have hInt19 : (6427321901063298223095969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1060301981710456867746523590766751956625608190589999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6814902148788436098170498132677578026318254309642551177552094250714508614031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (113025791417792730153121 : Int) * (153573256354092316912107744205803401386049384716285 : Int) * (6814902148788436098170498132677578026318254309642551177552094250714508614031 : Int) = (17357738840028850256695021607016230395931862881521601685505253445192275485 : Int) * 6427321901063298223095969 * 1060301981710456867746523590766751956625608190589999 := rfl
  have hBridge23 : ((q11EdgeS003G033082P04LogY ^ 2) * q11EdgeS003G033082P04LogH3) = N3.frac (17357738840028850256695021607016230395931862881521601685505253445192275485) (6814902148788436098170498132677578026318254309642551177552094250714508614031) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6814902148788436098170498132677578026318254309642551177552094250714508614031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34074510743942180490852490663387890131591271548212755887760471253572543070155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6814902148788436098170498132677578026318254309642551177552094250714508614031 + (17357738840028850256695021607016230395931862881521601685505253445192275485 : Int) * 5) * (34074510743942180490852490663387890131591271548212755887760471253572543070155 : Int) = (6901690842988580349453973240712659178297913624050159185979620517940469991456 : Int) * 5 * 6814902148788436098170498132677578026318254309642551177552094250714508614031 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G033082P04LogY ^ 2) * q11EdgeS003G033082P04LogH3)) = N3.frac (6901690842988580349453973240712659178297913624050159185979620517940469991456) (34074510743942180490852490663387890131591271548212755887760471253572543070155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34074510743942180490852490663387890131591271548212755887760471253572543070155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34074510743942180490852490663387890131591271548212755887760471253572543070155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6901690842988580349453973240712659178297913624050159185979620517940469991456 : Int) * 34074510743942180490852490663387890131591271548212755887760471253572543070155 = (6901690842988580349453973240712659178297913624050159185979620517940469991456 : Int) * 34074510743942180490852490663387890131591271548212755887760471253572543070155 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G033082P04LogY ^ 2) * q11EdgeS003G033082P04LogH3)) = q11EdgeS003G033082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P04LogY ^ 2) 2 3 q11EdgeS003G033082P04LogH3 q11EdgeS003G033082P04LogH2 q11EdgeS003G033082P04LogH3_exact hBridge32
theorem q11EdgeS003G033082P04LogH1_exact : hsum (q11EdgeS003G033082P04LogY ^ 2) 1 5 = q11EdgeS003G033082P04LogH1 := by
  have hBridge1 : q11EdgeS003G033082P04LogY = N3.frac (336193086511) (2535216342063) := rfl
  have hInt2 : (2535216342063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2535216342063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6427321901063298223095969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (336193086511 : Int) * (336193086511 : Int) * (6427321901063298223095969 : Int) = (113025791417792730153121 : Int) * 2535216342063 * 2535216342063 := rfl
  have hBridge6 : (q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogY) = N3.frac (113025791417792730153121) (6427321901063298223095969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P04LogY ^ 2) = (q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogY) := pow_two q11EdgeS003G033082P04LogY
  have hBridge8 : (q11EdgeS003G033082P04LogY ^ 2) = N3.frac (113025791417792730153121) (6427321901063298223095969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P04LogH1 = N3.frac (73782685460501795934431481944413906486814068875856304172781055128528634389253232719677334693929969241) (219007849172556235729507188162592622634601518883789659404320583743006185816859220008320879220464705195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P04LogH2 = N3.frac (6901690842988580349453973240712659178297913624050159185979620517940469991456) (34074510743942180490852490663387890131591271548212755887760471253572543070155) := rfl
  have hInt19 : (6427321901063298223095969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34074510743942180490852490663387890131591271548212755887760471253572543070155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (219007849172556235729507188162592622634601518883789659404320583743006185816859220008320879220464705195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (113025791417792730153121 : Int) * (6901690842988580349453973240712659178297913624050159185979620517940469991456 : Int) * (219007849172556235729507188162592622634601518883789659404320583743006185816859220008320879220464705195 : Int) = (780069069649717357929085890216365608613562581259751038007527214193239116966826050237041620441734176 : Int) * 6427321901063298223095969 * 34074510743942180490852490663387890131591271548212755887760471253572543070155 := rfl
  have hBridge23 : ((q11EdgeS003G033082P04LogY ^ 2) * q11EdgeS003G033082P04LogH2) = N3.frac (780069069649717357929085890216365608613562581259751038007527214193239116966826050237041620441734176) (219007849172556235729507188162592622634601518883789659404320583743006185816859220008320879220464705195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (219007849172556235729507188162592622634601518883789659404320583743006185816859220008320879220464705195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (219007849172556235729507188162592622634601518883789659404320583743006185816859220008320879220464705195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 219007849172556235729507188162592622634601518883789659404320583743006185816859220008320879220464705195 + (780069069649717357929085890216365608613562581259751038007527214193239116966826050237041620441734176 : Int) * 3) * (219007849172556235729507188162592622634601518883789659404320583743006185816859220008320879220464705195 : Int) = (73782685460501795934431481944413906486814068875856304172781055128528634389253232719677334693929969241 : Int) * 3 * 219007849172556235729507188162592622634601518883789659404320583743006185816859220008320879220464705195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G033082P04LogY ^ 2) * q11EdgeS003G033082P04LogH2)) = N3.frac (73782685460501795934431481944413906486814068875856304172781055128528634389253232719677334693929969241) (219007849172556235729507188162592622634601518883789659404320583743006185816859220008320879220464705195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (219007849172556235729507188162592622634601518883789659404320583743006185816859220008320879220464705195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (219007849172556235729507188162592622634601518883789659404320583743006185816859220008320879220464705195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73782685460501795934431481944413906486814068875856304172781055128528634389253232719677334693929969241 : Int) * 219007849172556235729507188162592622634601518883789659404320583743006185816859220008320879220464705195 = (73782685460501795934431481944413906486814068875856304172781055128528634389253232719677334693929969241 : Int) * 219007849172556235729507188162592622634601518883789659404320583743006185816859220008320879220464705195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G033082P04LogY ^ 2) * q11EdgeS003G033082P04LogH2)) = q11EdgeS003G033082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P04LogY ^ 2) 1 4 q11EdgeS003G033082P04LogH2 q11EdgeS003G033082P04LogH1 q11EdgeS003G033082P04LogH2_exact hBridge32
theorem q11EdgeS003G033082P04LogH0_exact : hsum (q11EdgeS003G033082P04LogY ^ 2) 0 6 = q11EdgeS003G033082P04LogH0 := by
  have hBridge1 : q11EdgeS003G033082P04LogY = N3.frac (336193086511) (2535216342063) := rfl
  have hInt2 : (2535216342063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2535216342063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6427321901063298223095969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (336193086511 : Int) * (336193086511 : Int) * (6427321901063298223095969 : Int) = (113025791417792730153121 : Int) * 2535216342063 * 2535216342063 := rfl
  have hBridge6 : (q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogY) = N3.frac (113025791417792730153121) (6427321901063298223095969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P04LogY ^ 2) = (q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogY) := pow_two q11EdgeS003G033082P04LogY
  have hBridge8 : (q11EdgeS003G033082P04LogY ^ 2) = N3.frac (113025791417792730153121) (6427321901063298223095969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P04LogH0 = N3.frac (1415973291908641514094054790236663600610397154548625557821469876902468492409467097649147777767768866751003687300653814528010116) (1407633945491538229755073056780847475463546486156102057626785204028355354975803062134705741963619526450763563225971145777858955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P04LogH1 = N3.frac (73782685460501795934431481944413906486814068875856304172781055128528634389253232719677334693929969241) (219007849172556235729507188162592622634601518883789659404320583743006185816859220008320879220464705195) := rfl
  have hInt19 : (6427321901063298223095969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (219007849172556235729507188162592622634601518883789659404320583743006185816859220008320879220464705195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1407633945491538229755073056780847475463546486156102057626785204028355354975803062134705741963619526450763563225971145777858955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (113025791417792730153121 : Int) * (73782685460501795934431481944413906486814068875856304172781055128528634389253232719677334693929969241 : Int) * (1407633945491538229755073056780847475463546486156102057626785204028355354975803062134705741963619526450763563225971145777858955 : Int) = (8339346417103284338981733455816125146850668392523500194684672874113137433664035514442035804149340300240124074682668750151161 : Int) * 6427321901063298223095969 * 219007849172556235729507188162592622634601518883789659404320583743006185816859220008320879220464705195 := rfl
  have hBridge23 : ((q11EdgeS003G033082P04LogY ^ 2) * q11EdgeS003G033082P04LogH1) = N3.frac (8339346417103284338981733455816125146850668392523500194684672874113137433664035514442035804149340300240124074682668750151161) (1407633945491538229755073056780847475463546486156102057626785204028355354975803062134705741963619526450763563225971145777858955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1407633945491538229755073056780847475463546486156102057626785204028355354975803062134705741963619526450763563225971145777858955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1407633945491538229755073056780847475463546486156102057626785204028355354975803062134705741963619526450763563225971145777858955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1407633945491538229755073056780847475463546486156102057626785204028355354975803062134705741963619526450763563225971145777858955 + (8339346417103284338981733455816125146850668392523500194684672874113137433664035514442035804149340300240124074682668750151161 : Int) * 1) * (1407633945491538229755073056780847475463546486156102057626785204028355354975803062134705741963619526450763563225971145777858955 : Int) = (1415973291908641514094054790236663600610397154548625557821469876902468492409467097649147777767768866751003687300653814528010116 : Int) * 1 * 1407633945491538229755073056780847475463546486156102057626785204028355354975803062134705741963619526450763563225971145777858955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G033082P04LogY ^ 2) * q11EdgeS003G033082P04LogH1)) = N3.frac (1415973291908641514094054790236663600610397154548625557821469876902468492409467097649147777767768866751003687300653814528010116) (1407633945491538229755073056780847475463546486156102057626785204028355354975803062134705741963619526450763563225971145777858955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1407633945491538229755073056780847475463546486156102057626785204028355354975803062134705741963619526450763563225971145777858955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1407633945491538229755073056780847475463546486156102057626785204028355354975803062134705741963619526450763563225971145777858955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1415973291908641514094054790236663600610397154548625557821469876902468492409467097649147777767768866751003687300653814528010116 : Int) * 1407633945491538229755073056780847475463546486156102057626785204028355354975803062134705741963619526450763563225971145777858955 = (1415973291908641514094054790236663600610397154548625557821469876902468492409467097649147777767768866751003687300653814528010116 : Int) * 1407633945491538229755073056780847475463546486156102057626785204028355354975803062134705741963619526450763563225971145777858955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G033082P04LogY ^ 2) * q11EdgeS003G033082P04LogH1)) = q11EdgeS003G033082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P04LogY ^ 2) 0 5 q11EdgeS003G033082P04LogH1 q11EdgeS003G033082P04LogH0 q11EdgeS003G033082P04LogH1_exact hBridge32
theorem q11EdgeS003G033082P04LogP0_exact : (q11EdgeS003G033082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G033082P04LogP0 := by
  have hBridge1 : q11EdgeS003G033082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G033082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G033082P04LogP1_exact : (q11EdgeS003G033082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G033082P04LogP1 := by
  have hBridge1 : q11EdgeS003G033082P04LogP1 = N3.frac (113025791417792730153121) (6427321901063298223095969) := rfl
  have hBridge2 : q11EdgeS003G033082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G033082P04LogY = N3.frac (336193086511) (2535216342063) := rfl
  have hInt4 : (2535216342063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2535216342063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6427321901063298223095969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (336193086511 : Int) * (336193086511 : Int) * (6427321901063298223095969 : Int) = (113025791417792730153121 : Int) * 2535216342063 * 2535216342063 := rfl
  have hBridge8 : (q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogY) = N3.frac (113025791417792730153121) (6427321901063298223095969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P04LogY ^ 2) = (q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogY) := pow_two q11EdgeS003G033082P04LogY
  have hBridge10 : (q11EdgeS003G033082P04LogY ^ 2) = N3.frac (113025791417792730153121) (6427321901063298223095969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6427321901063298223095969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6427321901063298223095969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (113025791417792730153121 : Int) * (6427321901063298223095969 : Int) = (113025791417792730153121 : Int) * 1 * 6427321901063298223095969 := rfl
  have hBridge15 : (q11EdgeS003G033082P04LogP0 * (q11EdgeS003G033082P04LogY ^ 2)) = N3.frac (113025791417792730153121) (6427321901063298223095969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6427321901063298223095969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6427321901063298223095969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (113025791417792730153121 : Int) * 6427321901063298223095969 = (113025791417792730153121 : Int) * 6427321901063298223095969 := rfl
  have hBridge19 : (q11EdgeS003G033082P04LogP0 * (q11EdgeS003G033082P04LogY ^ 2)) = q11EdgeS003G033082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P04LogY ^ 2) 0 q11EdgeS003G033082P04LogP0 q11EdgeS003G033082P04LogP1 q11EdgeS003G033082P04LogP0_exact hBridge19
theorem q11EdgeS003G033082P04LogP2_exact : (q11EdgeS003G033082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G033082P04LogP2 := by
  have hBridge1 : q11EdgeS003G033082P04LogP2 = N3.frac (12774829525618388773762869656220581244106040641) (41310466819887929912202217822081245063335384048961) := rfl
  have hBridge2 : q11EdgeS003G033082P04LogP1 = N3.frac (113025791417792730153121) (6427321901063298223095969) := rfl
  have hBridge3 : q11EdgeS003G033082P04LogY = N3.frac (336193086511) (2535216342063) := rfl
  have hInt4 : (2535216342063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2535216342063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6427321901063298223095969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (336193086511 : Int) * (336193086511 : Int) * (6427321901063298223095969 : Int) = (113025791417792730153121 : Int) * 2535216342063 * 2535216342063 := rfl
  have hBridge8 : (q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogY) = N3.frac (113025791417792730153121) (6427321901063298223095969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P04LogY ^ 2) = (q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogY) := pow_two q11EdgeS003G033082P04LogY
  have hBridge10 : (q11EdgeS003G033082P04LogY ^ 2) = N3.frac (113025791417792730153121) (6427321901063298223095969) := hBridge9.trans hBridge8
  have hInt11 : (6427321901063298223095969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6427321901063298223095969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (41310466819887929912202217822081245063335384048961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (113025791417792730153121 : Int) * (113025791417792730153121 : Int) * (41310466819887929912202217822081245063335384048961 : Int) = (12774829525618388773762869656220581244106040641 : Int) * 6427321901063298223095969 * 6427321901063298223095969 := rfl
  have hBridge15 : (q11EdgeS003G033082P04LogP1 * (q11EdgeS003G033082P04LogY ^ 2)) = N3.frac (12774829525618388773762869656220581244106040641) (41310466819887929912202217822081245063335384048961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41310466819887929912202217822081245063335384048961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (41310466819887929912202217822081245063335384048961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12774829525618388773762869656220581244106040641 : Int) * 41310466819887929912202217822081245063335384048961 = (12774829525618388773762869656220581244106040641 : Int) * 41310466819887929912202217822081245063335384048961 := rfl
  have hBridge19 : (q11EdgeS003G033082P04LogP1 * (q11EdgeS003G033082P04LogY ^ 2)) = q11EdgeS003G033082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P04LogY ^ 2) 1 q11EdgeS003G033082P04LogP1 q11EdgeS003G033082P04LogP2 q11EdgeS003G033082P04LogP1_exact hBridge19
theorem q11EdgeS003G033082P04LogP3_exact : (q11EdgeS003G033082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G033082P04LogP3 := by
  have hBridge1 : q11EdgeS003G033082P04LogP3 = N3.frac (1443885217360404060048874645108184259328751816119182780573100978990561) (265515668134614393435214212961464078947464453622437058865666009768097738209) := rfl
  have hBridge2 : q11EdgeS003G033082P04LogP2 = N3.frac (12774829525618388773762869656220581244106040641) (41310466819887929912202217822081245063335384048961) := rfl
  have hBridge3 : q11EdgeS003G033082P04LogY = N3.frac (336193086511) (2535216342063) := rfl
  have hInt4 : (2535216342063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2535216342063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6427321901063298223095969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (336193086511 : Int) * (336193086511 : Int) * (6427321901063298223095969 : Int) = (113025791417792730153121 : Int) * 2535216342063 * 2535216342063 := rfl
  have hBridge8 : (q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogY) = N3.frac (113025791417792730153121) (6427321901063298223095969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P04LogY ^ 2) = (q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogY) := pow_two q11EdgeS003G033082P04LogY
  have hBridge10 : (q11EdgeS003G033082P04LogY ^ 2) = N3.frac (113025791417792730153121) (6427321901063298223095969) := hBridge9.trans hBridge8
  have hInt11 : (41310466819887929912202217822081245063335384048961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6427321901063298223095969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (265515668134614393435214212961464078947464453622437058865666009768097738209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12774829525618388773762869656220581244106040641 : Int) * (113025791417792730153121 : Int) * (265515668134614393435214212961464078947464453622437058865666009768097738209 : Int) = (1443885217360404060048874645108184259328751816119182780573100978990561 : Int) * 41310466819887929912202217822081245063335384048961 * 6427321901063298223095969 := rfl
  have hBridge15 : (q11EdgeS003G033082P04LogP2 * (q11EdgeS003G033082P04LogY ^ 2)) = N3.frac (1443885217360404060048874645108184259328751816119182780573100978990561) (265515668134614393435214212961464078947464453622437058865666009768097738209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (265515668134614393435214212961464078947464453622437058865666009768097738209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (265515668134614393435214212961464078947464453622437058865666009768097738209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1443885217360404060048874645108184259328751816119182780573100978990561 : Int) * 265515668134614393435214212961464078947464453622437058865666009768097738209 = (1443885217360404060048874645108184259328751816119182780573100978990561 : Int) * 265515668134614393435214212961464078947464453622437058865666009768097738209 := rfl
  have hBridge19 : (q11EdgeS003G033082P04LogP2 * (q11EdgeS003G033082P04LogY ^ 2)) = q11EdgeS003G033082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P04LogY ^ 2) 2 q11EdgeS003G033082P04LogP2 q11EdgeS003G033082P04LogP3 q11EdgeS003G033082P04LogP2_exact hBridge19
theorem q11EdgeS003G033082P04LogP4_exact : (q11EdgeS003G033082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G033082P04LogP4 := by
  have hBridge1 : q11EdgeS003G033082P04LogP4 = N3.frac (163196269408611347955371309941542507970654484641154654769423357573894747681023919425543690881) (1706554668877061577113043024643578877672219627665893449903796756439009240131370545519383474445179521) := rfl
  have hBridge2 : q11EdgeS003G033082P04LogP3 = N3.frac (1443885217360404060048874645108184259328751816119182780573100978990561) (265515668134614393435214212961464078947464453622437058865666009768097738209) := rfl
  have hBridge3 : q11EdgeS003G033082P04LogY = N3.frac (336193086511) (2535216342063) := rfl
  have hInt4 : (2535216342063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2535216342063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6427321901063298223095969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (336193086511 : Int) * (336193086511 : Int) * (6427321901063298223095969 : Int) = (113025791417792730153121 : Int) * 2535216342063 * 2535216342063 := rfl
  have hBridge8 : (q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogY) = N3.frac (113025791417792730153121) (6427321901063298223095969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P04LogY ^ 2) = (q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogY) := pow_two q11EdgeS003G033082P04LogY
  have hBridge10 : (q11EdgeS003G033082P04LogY ^ 2) = N3.frac (113025791417792730153121) (6427321901063298223095969) := hBridge9.trans hBridge8
  have hInt11 : (265515668134614393435214212961464078947464453622437058865666009768097738209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6427321901063298223095969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1706554668877061577113043024643578877672219627665893449903796756439009240131370545519383474445179521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1443885217360404060048874645108184259328751816119182780573100978990561 : Int) * (113025791417792730153121 : Int) * (1706554668877061577113043024643578877672219627665893449903796756439009240131370545519383474445179521 : Int) = (163196269408611347955371309941542507970654484641154654769423357573894747681023919425543690881 : Int) * 265515668134614393435214212961464078947464453622437058865666009768097738209 * 6427321901063298223095969 := rfl
  have hBridge15 : (q11EdgeS003G033082P04LogP3 * (q11EdgeS003G033082P04LogY ^ 2)) = N3.frac (163196269408611347955371309941542507970654484641154654769423357573894747681023919425543690881) (1706554668877061577113043024643578877672219627665893449903796756439009240131370545519383474445179521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1706554668877061577113043024643578877672219627665893449903796756439009240131370545519383474445179521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1706554668877061577113043024643578877672219627665893449903796756439009240131370545519383474445179521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (163196269408611347955371309941542507970654484641154654769423357573894747681023919425543690881 : Int) * 1706554668877061577113043024643578877672219627665893449903796756439009240131370545519383474445179521 = (163196269408611347955371309941542507970654484641154654769423357573894747681023919425543690881 : Int) * 1706554668877061577113043024643578877672219627665893449903796756439009240131370545519383474445179521 := rfl
  have hBridge19 : (q11EdgeS003G033082P04LogP3 * (q11EdgeS003G033082P04LogY ^ 2)) = q11EdgeS003G033082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P04LogY ^ 2) 3 q11EdgeS003G033082P04LogP3 q11EdgeS003G033082P04LogP4 q11EdgeS003G033082P04LogP3_exact hBridge19
theorem q11EdgeS003G033082P04LogP5_exact : (q11EdgeS003G033082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G033082P04LogP5 := by
  have hBridge1 : q11EdgeS003G033082P04LogP5 = N3.frac (18445387506339614761260071544219481677934623079929283396591656514728441786905681484380831418648505784807770621389601) (10968576198635362829260309533357253055560102489528067981507417174246924843967296588062642145171061245070884908254320616450849) := rfl
  have hBridge2 : q11EdgeS003G033082P04LogP4 = N3.frac (163196269408611347955371309941542507970654484641154654769423357573894747681023919425543690881) (1706554668877061577113043024643578877672219627665893449903796756439009240131370545519383474445179521) := rfl
  have hBridge3 : q11EdgeS003G033082P04LogY = N3.frac (336193086511) (2535216342063) := rfl
  have hInt4 : (2535216342063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2535216342063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6427321901063298223095969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (336193086511 : Int) * (336193086511 : Int) * (6427321901063298223095969 : Int) = (113025791417792730153121 : Int) * 2535216342063 * 2535216342063 := rfl
  have hBridge8 : (q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogY) = N3.frac (113025791417792730153121) (6427321901063298223095969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P04LogY ^ 2) = (q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogY) := pow_two q11EdgeS003G033082P04LogY
  have hBridge10 : (q11EdgeS003G033082P04LogY ^ 2) = N3.frac (113025791417792730153121) (6427321901063298223095969) := hBridge9.trans hBridge8
  have hInt11 : (1706554668877061577113043024643578877672219627665893449903796756439009240131370545519383474445179521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6427321901063298223095969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10968576198635362829260309533357253055560102489528067981507417174246924843967296588062642145171061245070884908254320616450849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (163196269408611347955371309941542507970654484641154654769423357573894747681023919425543690881 : Int) * (113025791417792730153121 : Int) * (10968576198635362829260309533357253055560102489528067981507417174246924843967296588062642145171061245070884908254320616450849 : Int) = (18445387506339614761260071544219481677934623079929283396591656514728441786905681484380831418648505784807770621389601 : Int) * 1706554668877061577113043024643578877672219627665893449903796756439009240131370545519383474445179521 * 6427321901063298223095969 := rfl
  have hBridge15 : (q11EdgeS003G033082P04LogP4 * (q11EdgeS003G033082P04LogY ^ 2)) = N3.frac (18445387506339614761260071544219481677934623079929283396591656514728441786905681484380831418648505784807770621389601) (10968576198635362829260309533357253055560102489528067981507417174246924843967296588062642145171061245070884908254320616450849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10968576198635362829260309533357253055560102489528067981507417174246924843967296588062642145171061245070884908254320616450849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10968576198635362829260309533357253055560102489528067981507417174246924843967296588062642145171061245070884908254320616450849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18445387506339614761260071544219481677934623079929283396591656514728441786905681484380831418648505784807770621389601 : Int) * 10968576198635362829260309533357253055560102489528067981507417174246924843967296588062642145171061245070884908254320616450849 = (18445387506339614761260071544219481677934623079929283396591656514728441786905681484380831418648505784807770621389601 : Int) * 10968576198635362829260309533357253055560102489528067981507417174246924843967296588062642145171061245070884908254320616450849 := rfl
  have hBridge19 : (q11EdgeS003G033082P04LogP4 * (q11EdgeS003G033082P04LogY ^ 2)) = q11EdgeS003G033082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P04LogY ^ 2) 4 q11EdgeS003G033082P04LogP4 q11EdgeS003G033082P04LogP5 q11EdgeS003G033082P04LogP4_exact hBridge19
theorem q11EdgeS003G033082P04LogP6_exact : (q11EdgeS003G033082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G033082P04LogP6 := by
  have hBridge1 : q11EdgeS003G033082P04LogP6 = N3.frac (2084804520911901278032591881615370076572244404227581672054629619405037956642660032155334271053104289932783487339630039599099440718527094721) (70498570024970685208852467875045429754453372540933411467533535685650928756098810112850580294072609078590446780140446676348586948597811203781498527681) := rfl
  have hBridge2 : q11EdgeS003G033082P04LogP5 = N3.frac (18445387506339614761260071544219481677934623079929283396591656514728441786905681484380831418648505784807770621389601) (10968576198635362829260309533357253055560102489528067981507417174246924843967296588062642145171061245070884908254320616450849) := rfl
  have hBridge3 : q11EdgeS003G033082P04LogY = N3.frac (336193086511) (2535216342063) := rfl
  have hInt4 : (2535216342063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2535216342063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6427321901063298223095969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (336193086511 : Int) * (336193086511 : Int) * (6427321901063298223095969 : Int) = (113025791417792730153121 : Int) * 2535216342063 * 2535216342063 := rfl
  have hBridge8 : (q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogY) = N3.frac (113025791417792730153121) (6427321901063298223095969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P04LogY ^ 2) = (q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogY) := pow_two q11EdgeS003G033082P04LogY
  have hBridge10 : (q11EdgeS003G033082P04LogY ^ 2) = N3.frac (113025791417792730153121) (6427321901063298223095969) := hBridge9.trans hBridge8
  have hInt11 : (10968576198635362829260309533357253055560102489528067981507417174246924843967296588062642145171061245070884908254320616450849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6427321901063298223095969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (70498570024970685208852467875045429754453372540933411467533535685650928756098810112850580294072609078590446780140446676348586948597811203781498527681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18445387506339614761260071544219481677934623079929283396591656514728441786905681484380831418648505784807770621389601 : Int) * (113025791417792730153121 : Int) * (70498570024970685208852467875045429754453372540933411467533535685650928756098810112850580294072609078590446780140446676348586948597811203781498527681 : Int) = (2084804520911901278032591881615370076572244404227581672054629619405037956642660032155334271053104289932783487339630039599099440718527094721 : Int) * 10968576198635362829260309533357253055560102489528067981507417174246924843967296588062642145171061245070884908254320616450849 * 6427321901063298223095969 := rfl
  have hBridge15 : (q11EdgeS003G033082P04LogP5 * (q11EdgeS003G033082P04LogY ^ 2)) = N3.frac (2084804520911901278032591881615370076572244404227581672054629619405037956642660032155334271053104289932783487339630039599099440718527094721) (70498570024970685208852467875045429754453372540933411467533535685650928756098810112850580294072609078590446780140446676348586948597811203781498527681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (70498570024970685208852467875045429754453372540933411467533535685650928756098810112850580294072609078590446780140446676348586948597811203781498527681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (70498570024970685208852467875045429754453372540933411467533535685650928756098810112850580294072609078590446780140446676348586948597811203781498527681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2084804520911901278032591881615370076572244404227581672054629619405037956642660032155334271053104289932783487339630039599099440718527094721 : Int) * 70498570024970685208852467875045429754453372540933411467533535685650928756098810112850580294072609078590446780140446676348586948597811203781498527681 = (2084804520911901278032591881615370076572244404227581672054629619405037956642660032155334271053104289932783487339630039599099440718527094721 : Int) * 70498570024970685208852467875045429754453372540933411467533535685650928756098810112850580294072609078590446780140446676348586948597811203781498527681 := rfl
  have hBridge19 : (q11EdgeS003G033082P04LogP5 * (q11EdgeS003G033082P04LogY ^ 2)) = q11EdgeS003G033082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P04LogY ^ 2) 5 q11EdgeS003G033082P04LogP5 q11EdgeS003G033082P04LogP6 q11EdgeS003G033082P04LogP5_exact hBridge19
def q11EdgeS003G033082P04LogPositive : QI := ⟨((263865443903 : Rat) / 274877906944), ((65966360977 : Rat) / 68719476736)⟩
theorem q11EdgeS003G033082P04LogPositive_exact : logPos q11EdgeS003G033082P04LogArgument q11EdgeS003G033082P04LogK = q11EdgeS003G033082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G033082P04LogArgument q11EdgeS003G033082P04LogK q11EdgeS003G033082P04LogDown q11EdgeS003G033082P04LogUp q11EdgeS003G033082P04LogY q11EdgeS003G033082P04LogH0 q11EdgeS003G033082P04LogP6 q11EdgeS003G033082P04LogPositive
    q11EdgeS003G033082P04LogDown_exact q11EdgeS003G033082P04LogUp_exact q11EdgeS003G033082P04LogY_exact q11EdgeS003G033082P04LogH0_exact q11EdgeS003G033082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P04LogDown = N3.frac (1435704714287) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G033082P04LogUp = N3.frac (89731544643) (68719476736) := rfl
  have hBridge6 : q11EdgeS003G033082P04LogY = N3.frac (336193086511) (2535216342063) := rfl
  have hBridge7 : q11EdgeS003G033082P04LogH0 = N3.frac (1415973291908641514094054790236663600610397154548625557821469876902468492409467097649147777767768866751003687300653814528010116) (1407633945491538229755073056780847475463546486156102057626785204028355354975803062134705741963619526450763563225971145777858955) := rfl
  have hBridge8 : q11EdgeS003G033082P04LogP6 = N3.frac (2084804520911901278032591881615370076572244404227581672054629619405037956642660032155334271053104289932783487339630039599099440718527094721) (70498570024970685208852467875045429754453372540933411467533535685650928756098810112850580294072609078590446780140446676348586948597811203781498527681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1435704714287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1435704714286 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G033082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2535216342063 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2535216342062 rfl
  have hInt15 : (0 : Int) * 2535216342063 ≤ (336193086511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 336193086511 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G033082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2535216342063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1407633945491538229755073056780847475463546486156102057626785204028355354975803062134705741963619526450763563225971145777858955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3568656582252765881358778779429268034981820467933830128143086015806978195171653325061022995301889854671985074035030392079728506671047724165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (336193086511 : Int) * (1415973291908641514094054790236663600610397154548625557821469876902468492409467097649147777767768866751003687300653814528010116 : Int) * (3568656582252765881358778779429268034981820467933830128143086015806978195171653325061022995301889854671985074035030392079728506671047724165 : Int) = (476040431423907372856308587884808604044016002985234309316819055018652110578067718795368023576502921087072614140748699934477453561071145276 : Int) * 2535216342063 * 1407633945491538229755073056780847475463546486156102057626785204028355354975803062134705741963619526450763563225971145777858955 := rfl
  have hBridge21 : (q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogH0) = N3.frac (476040431423907372856308587884808604044016002985234309316819055018652110578067718795368023576502921087072614140748699934477453561071145276) (3568656582252765881358778779429268034981820467933830128143086015806978195171653325061022995301889854671985074035030392079728506671047724165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3568656582252765881358778779429268034981820467933830128143086015806978195171653325061022995301889854671985074035030392079728506671047724165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3568656582252765881358778779429268034981820467933830128143086015806978195171653325061022995301889854671985074035030392079728506671047724165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (476040431423907372856308587884808604044016002985234309316819055018652110578067718795368023576502921087072614140748699934477453561071145276 : Int) * (3568656582252765881358778779429268034981820467933830128143086015806978195171653325061022995301889854671985074035030392079728506671047724165 : Int) = (952080862847814745712617175769617208088032005970468618633638110037304221156135437590736047153005842174145228281497399868954907122142290552 : Int) * 1 * 3568656582252765881358778779429268034981820467933830128143086015806978195171653325061022995301889854671985074035030392079728506671047724165 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogH0)) = N3.frac (952080862847814745712617175769617208088032005970468618633638110037304221156135437590736047153005842174145228281497399868954907122142290552) (3568656582252765881358778779429268034981820467933830128143086015806978195171653325061022995301889854671985074035030392079728506671047724165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2535216342063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (70498570024970685208852467875045429754453372540933411467533535685650928756098810112850580294072609078590446780140446676348586948597811203781498527681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (178729126819378439123993612792002892982031099417319011156380027025757022238135444076487880402825630829146637374044539616207370661303045927019209370464044970145903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (336193086511 : Int) * (2084804520911901278032591881615370076572244404227581672054629619405037956642660032155334271053104289932783487339630039599099440718527094721 : Int) * (178729126819378439123993612792002892982031099417319011156380027025757022238135444076487880402825630829146637374044539616207370661303045927019209370464044970145903 : Int) = (700896866657458734975102626333472382580333257331919019205380126754700930106804471303560336378279413620477505334204515141674394031175495556034644408431 : Int) * 2535216342063 * 70498570024970685208852467875045429754453372540933411467533535685650928756098810112850580294072609078590446780140446676348586948597811203781498527681 := rfl
  have hBridge31 : (q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogP6) = N3.frac (700896866657458734975102626333472382580333257331919019205380126754700930106804471303560336378279413620477505334204515141674394031175495556034644408431) (178729126819378439123993612792002892982031099417319011156380027025757022238135444076487880402825630829146637374044539616207370661303045927019209370464044970145903) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2535216342063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2535216342063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6427321901063298223095969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (336193086511 : Int) * (336193086511 : Int) * (6427321901063298223095969 : Int) = (113025791417792730153121 : Int) * 2535216342063 * 2535216342063 := rfl
  have hBridge36 : (q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogY) = N3.frac (113025791417792730153121) (6427321901063298223095969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G033082P04LogY ^ 2) = (q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogY) := pow_two q11EdgeS003G033082P04LogY
  have hBridge38 : (q11EdgeS003G033082P04LogY ^ 2) = N3.frac (113025791417792730153121) (6427321901063298223095969) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6427321901063298223095969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6427321901063298223095969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6427321901063298223095969 - (113025791417792730153121 : Int) * 1) * (6427321901063298223095969 : Int) = (6314296109645505492942848 : Int) * 1 * 6427321901063298223095969 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G033082P04LogY ^ 2)) = N3.frac (6314296109645505492942848) (6427321901063298223095969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (178729126819378439123993612792002892982031099417319011156380027025757022238135444076487880402825630829146637374044539616207370661303045927019209370464044970145903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6427321901063298223095969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (175586137979060770016279246569972709020097110622020383803039190621227661557232224246250838193784958149620932461270497173520919187071705784559007119886176250494976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6314296109645505492942848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (700896866657458734975102626333472382580333257331919019205380126754700930106804471303560336378279413620477505334204515141674394031175495556034644408431 : Int) * 6427321901063298223095969 * (175586137979060770016279246569972709020097110622020383803039190621227661557232224246250838193784958149620932461270497173520919187071705784559007119886176250494976 : Int) = (700896866657458734975102626333472382580333257331919019205380126754700930106804471303560336378279413620477505334204515141674394031175495556034644408431 : Int) * 178729126819378439123993612792002892982031099417319011156380027025757022238135444076487880402825630829146637374044539616207370661303045927019209370464044970145903 * (6314296109645505492942848 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogP6) / ((1 : Rat) - (q11EdgeS003G033082P04LogY ^ 2))) = N3.frac (700896866657458734975102626333472382580333257331919019205380126754700930106804471303560336378279413620477505334204515141674394031175495556034644408431) (175586137979060770016279246569972709020097110622020383803039190621227661557232224246250838193784958149620932461270497173520919187071705784559007119886176250494976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (175586137979060770016279246569972709020097110622020383803039190621227661557232224246250838193784958149620932461270497173520919187071705784559007119886176250494976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (87793068989530385008139623284986354510048555311010191901519595310613830778616112123125419096892479074810466230635248586760459593535852892279503559943088125247488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (700896866657458734975102626333472382580333257331919019205380126754700930106804471303560336378279413620477505334204515141674394031175495556034644408431 : Int) * (87793068989530385008139623284986354510048555311010191901519595310613830778616112123125419096892479074810466230635248586760459593535852892279503559943088125247488 : Int) = (700896866657458734975102626333472382580333257331919019205380126754700930106804471303560336378279413620477505334204515141674394031175495556034644408431 : Int) * 1 * 175586137979060770016279246569972709020097110622020383803039190621227661557232224246250838193784958149620932461270497173520919187071705784559007119886176250494976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogP6) / ((1 : Rat) - (q11EdgeS003G033082P04LogY ^ 2)))) = N3.frac (700896866657458734975102626333472382580333257331919019205380126754700930106804471303560336378279413620477505334204515141674394031175495556034644408431) (87793068989530385008139623284986354510048555311010191901519595310613830778616112123125419096892479074810466230635248586760459593535852892279503559943088125247488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G033082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G033082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G033082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G033082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((89731544643 : Int) * 1099511627776 - (1435704714287 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G033082P04LogUp - q11EdgeS003G033082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1435704714287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1435704714287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1435704714287 : Int) = (1 : Int) * 1099511627776 * (1435704714287 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G033082P04LogUp - q11EdgeS003G033082P04LogDown) / q11EdgeS003G033082P04LogDown) = N3.frac (1) (1435704714287) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3568656582252765881358778779429268034981820467933830128143086015806978195171653325061022995301889854671985074035030392079728506671047724165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (87793068989530385008139623284986354510048555311010191901519595310613830778616112123125419096892479074810466230635248586760459593535852892279503559943088125247488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (33800331560969198228133754964719746486368693794738923882085044194586324849767203167403286352303604443802029498794570705902776943511303363527608870578088928220282880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((952080862847814745712617175769617208088032005970468618633638110037304221156135437590736047153005842174145228281497399868954907122142290552 : Int) * 87793068989530385008139623284986354510048555311010191901519595310613830778616112123125419096892479074810466230635248586760459593535852892279503559943088125247488 - (700896866657458734975102626333472382580333257331919019205380126754700930106804471303560336378279413620477505334204515141674394031175495556034644408431 : Int) * 3568656582252765881358778779429268034981820467933830128143086015806978195171653325061022995301889854671985074035030392079728506671047724165) * (33800331560969198228133754964719746486368693794738923882085044194586324849767203167403286352303604443802029498794570705902776943511303363527608870578088928220282880 : Int) = (9017580732251993808386929058683201432063869240104609134350338825550291482109235291098456051178422273567852202790699669790833042267980137742264766903536650822312209 : Int) * 3568656582252765881358778779429268034981820467933830128143086015806978195171653325061022995301889854671985074035030392079728506671047724165 * 87793068989530385008139623284986354510048555311010191901519595310613830778616112123125419096892479074810466230635248586760459593535852892279503559943088125247488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogP6) / ((1 : Rat) - (q11EdgeS003G033082P04LogY ^ 2))))) = N3.frac (9017580732251993808386929058683201432063869240104609134350338825550291482109235291098456051178422273567852202790699669790833042267980137742264766903536650822312209) (33800331560969198228133754964719746486368693794738923882085044194586324849767203167403286352303604443802029498794570705902776943511303363527608870578088928220282880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G033082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (33800331560969198228133754964719746486368693794738923882085044194586324849767203167403286352303604443802029498794570705902776943511303363527608870578088928220282880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3223450809571189711392760750267004631649846438859836948593620700319893345810623471012428889494286007290080022696930952635076231337671600678215872819718258688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((9017580732251993808386929058683201432063869240104609134350338825550291482109235291098456051178422273567852202790699669790833042267980137742264766903536650822312209 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 33800331560969198228133754964719746486368693794738923882085044194586324849767203167403286352303604443802029498794570705902776943511303363527608870578088928220282880) * (3223450809571189711392760750267004631649846438859836948593620700319893345810623471012428889494286007290080022696930952635076231337671600678215872819718258688000000000000000000000 : Int) = (3094309354374802469385426166300626447447518935128298747929521021756257506650453095187271549892472059496688126484496436070732074477031126618376922608866094862501680245125446355521 : Int) * 33800331560969198228133754964719746486368693794738923882085044194586324849767203167403286352303604443802029498794570705902776943511303363527608870578088928220282880 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogP6) / ((1 : Rat) - (q11EdgeS003G033082P04LogY ^ 2))))) + ((q11EdgeS003G033082P04LogK : Rat) * L2.lo)) = N3.frac (3094309354374802469385426166300626447447518935128298747929521021756257506650453095187271549892472059496688126484496436070732074477031126618376922608866094862501680245125446355521) (3223450809571189711392760750267004631649846438859836948593620700319893345810623471012428889494286007290080022696930952635076231337671600678215872819718258688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3568656582252765881358778779429268034981820467933830128143086015806978195171653325061022995301889854671985074035030392079728506671047724165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (87793068989530385008139623284986354510048555311010191901519595310613830778616112123125419096892479074810466230635248586760459593535852892279503559943088125247488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (33800331560969198228133754964719746486368693794738923882085044194586324849767203167403286352303604443802029498794570705902776943511303363527608870578088928220282880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((952080862847814745712617175769617208088032005970468618633638110037304221156135437590736047153005842174145228281497399868954907122142290552 : Int) * 87793068989530385008139623284986354510048555311010191901519595310613830778616112123125419096892479074810466230635248586760459593535852892279503559943088125247488 + (700896866657458734975102626333472382580333257331919019205380126754700930106804471303560336378279413620477505334204515141674394031175495556034644408431 : Int) * 3568656582252765881358778779429268034981820467933830128143086015806978195171653325061022995301889854671985074035030392079728506671047724165) * (33800331560969198228133754964719746486368693794738923882085044194586324849767203167403286352303604443802029498794570705902776943511303363527608870578088928220282880 : Int) = (9017580732791684395713172284614030454340642974691465742495916470338434179710355007280695494082163732579127351278467348898170518927069421146269898481683327016804079 : Int) * 3568656582252765881358778779429268034981820467933830128143086015806978195171653325061022995301889854671985074035030392079728506671047724165 * 87793068989530385008139623284986354510048555311010191901519595310613830778616112123125419096892479074810466230635248586760459593535852892279503559943088125247488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogP6) / ((1 : Rat) - (q11EdgeS003G033082P04LogY ^ 2))))) = N3.frac (9017580732791684395713172284614030454340642974691465742495916470338434179710355007280695494082163732579127351278467348898170518927069421146269898481683327016804079) (33800331560969198228133754964719746486368693794738923882085044194586324849767203167403286352303604443802029498794570705902776943511303363527608870578088928220282880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (33800331560969198228133754964719746486368693794738923882085044194586324849767203167403286352303604443802029498794570705902776943511303363527608870578088928220282880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1435704714287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (33800331560969198228133754964719746486368693794738923882085044194586324849767203167403286352303604443802029498794570705902776943511303363527608870578088928220282880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((9017580732791684395713172284614030454340642974691465742495916470338434179710355007280695494082163732579127351278467348898170518927069421146269898481683327016804079 : Int) * 1435704714287 + (1 : Int) * 33800331560969198228133754964719746486368693794738923882085044194586324849767203167403286352303604443802029498794570705902776943511303363527608870578088928220282880) * (33800331560969198228133754964719746486368693794738923882085044194586324849767203167403286352303604443802029498794570705902776943511303363527608870578088928220282880 : Int) = (9017580732815227072159529937297776611243269540459860140495510787792351430751234485650253033109189782067704239966304075221955111760116703876322098630691563419246319 : Int) * 33800331560969198228133754964719746486368693794738923882085044194586324849767203167403286352303604443802029498794570705902776943511303363527608870578088928220282880 * 1435704714287 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogP6) / ((1 : Rat) - (q11EdgeS003G033082P04LogY ^ 2))))) + ((q11EdgeS003G033082P04LogUp - q11EdgeS003G033082P04LogDown) / q11EdgeS003G033082P04LogDown)) = N3.frac (9017580732815227072159529937297776611243269540459860140495510787792351430751234485650253033109189782067704239966304075221955111760116703876322098630691563419246319) (33800331560969198228133754964719746486368693794738923882085044194586324849767203167403286352303604443802029498794570705902776943511303363527608870578088928220282880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G033082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (33800331560969198228133754964719746486368693794738923882085044194586324849767203167403286352303604443802029498794570705902776943511303363527608870578088928220282880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3223450809571189711392760750267004631649846438859836948593620700319893345810623471012428889494286007290080022696930952635076231337671600678215872819718258688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((9017580732815227072159529937297776611243269540459860140495510787792351430751234485650253033109189782067704239966304075221955111760116703876322098630691563419246319 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 33800331560969198228133754964719746486368693794738923882085044194586324849767203167403286352303604443802029498794570705902776943511303363527608870578088928220282880) * (3223450809571189711392760750267004631649846438859836948593620700319893345810623471012428889494286007290080022696930952635076231337671600678215872819718258688000000000000000000000 : Int) = (3094309354428516579169209240696334949016078014805877745792483807099122389360345772374846251848318341661000043172262321411892285943909172352778635853367801554287656547327488832959 : Int) * 33800331560969198228133754964719746486368693794738923882085044194586324849767203167403286352303604443802029498794570705902776943511303363527608870578088928220282880 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogP6) / ((1 : Rat) - (q11EdgeS003G033082P04LogY ^ 2))))) + ((q11EdgeS003G033082P04LogUp - q11EdgeS003G033082P04LogDown) / q11EdgeS003G033082P04LogDown)) + ((q11EdgeS003G033082P04LogK : Rat) * L2.hi)) = N3.frac (3094309354428516579169209240696334949016078014805877745792483807099122389360345772374846251848318341661000043172262321411892285943909172352778635853367801554287656547327488832959) (3223450809571189711392760750267004631649846438859836948593620700319893345810623471012428889494286007290080022696930952635076231337671600678215872819718258688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3223450809571189711392760750267004631649846438859836948593620700319893345810623471012428889494286007290080022696930952635076231337671600678215872819718258688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1055461775612 : Int) * 3223450809571189711392760750267004631649846438859836948593620700319893345810623471012428889494286007290080022696930952635076231337671600678215872819718258688000000000000000000000 ≤ (3094309354374802469385426166300626447447518935128298747929521021756257506650453095187271549892472059496688126484496436070732074477031126618376922608866094862501680245125446355521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3195912806525243441151049783762729289359401182183497779559834275314637929753606351881909923248844122708448640621115279577612354414823958245734051472427832796942211677461514551296 rfl
  have hInt114 : (3094309354374802469385426166300626447447518935128298747929521021756257506650453095187271549892472059496688126484496436070732074477031126618376922608866094862501680245125446355521 : Int) * 1099511627776 < ((1055461775612 : Int)+1) * 3223450809571189711392760750267004631649846438859836948593620700319893345810623471012428889494286007290080022696930952635076231337671600678215872819718258688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27538003045946270241710966504275342290445256676339169033786425005255416057017119130518966245441884581631382075815673057463876922847642432481821347290425891057788322538485448703 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogP6) / ((1 : Rat) - (q11EdgeS003G033082P04LogY ^ 2))))) + ((q11EdgeS003G033082P04LogK : Rat) * L2.lo))) = N3.frac (1055461775612) 1099511627776 := root129_rdn_cert (1055461775612 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3223450809571189711392760750267004631649846438859836948593620700319893345810623471012428889494286007290080022696930952635076231337671600678215872819718258688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1055461775632 : Int)-1) * 3223450809571189711392760750267004631649846438859836948593620700319893345810623471012428889494286007290080022696930952635076231337671600678215872819718258688000000000000000000000 < (3094309354428516579169209240696334949016078014805877745792483807099122389360345772374846251848318341661000043172262321411892285943909172352778635853367801554287656547327488832959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009635707578734460791757637137884247131684034983633250725282424818079832124522631716357604977801796556895145640268381862624733308864636304882274593491650368471229277212648669183 rfl
  have hInt118 : (3094309354428516579169209240696334949016078014805877745792483807099122389360345772374846251848318341661000043172262321411892285943909172352778635853367801554287656547327488832959 : Int) * 1099511627776 ≤ (1055461775632 : Int) * 3223450809571189711392760750267004631649846438859836948593620700319893345810623471012428889494286007290080022696930952635076231337671600678215872819718258688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2213815101992455250601003113129120384518162403876203697868338275501813513686100839296071284516484210733184877056662570772451498028806964373333598226226608319528770722787351330816 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogP6) / ((1 : Rat) - (q11EdgeS003G033082P04LogY ^ 2))))) + ((q11EdgeS003G033082P04LogUp - q11EdgeS003G033082P04LogDown) / q11EdgeS003G033082P04LogDown)) + ((q11EdgeS003G033082P04LogK : Rat) * L2.hi))) = N3.frac (1055461775632) 1099511627776 := root129_rup_cert (1055461775632 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G033082P04LogPositive.lo = N3.frac (263865443903) (274877906944) := rfl
  have hBridge121 : q11EdgeS003G033082P04LogPositive.hi = N3.frac (65966360977) (68719476736) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1055461775612 : Int) * 274877906944 = (263865443903 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogP6) / ((1 : Rat) - (q11EdgeS003G033082P04LogY ^ 2))))) + ((q11EdgeS003G033082P04LogK : Rat) * L2.lo))) = q11EdgeS003G033082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1055461775632 : Int) * 68719476736 = (65966360977 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G033082P04LogY * q11EdgeS003G033082P04LogP6) / ((1 : Rat) - (q11EdgeS003G033082P04LogY ^ 2))))) + ((q11EdgeS003G033082P04LogUp - q11EdgeS003G033082P04LogDown) / q11EdgeS003G033082P04LogDown)) + ((q11EdgeS003G033082P04LogK : Rat) * L2.hi))) = q11EdgeS003G033082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G033082P04LogValue : QI := ⟨((263865443903 : Rat) / 274877906944), ((65966360977 : Rat) / 68719476736)⟩
theorem q11EdgeS003G033082P04LogValue_exact : logI q11EdgeS003G033082P04LogArgument = q11EdgeS003G033082P04LogValue := by
  refine q11LogI082_exact q11EdgeS003G033082P04LogArgument q11EdgeS003G033082P04LogK q11EdgeS003G033082P04LogPositive q11EdgeS003G033082P04LogValue q11EdgeS003G033082P04LogK_exact q11EdgeS003G033082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P04LogArgument = N3.frac (4443002079414648138334960791207458566675721) (1701301249461360788202647913398418025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1701301249461360788202647913398418025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1701301249461360788202647913398418024999999 rfl
  have hInt7 : (0 : Int) * 1701301249461360788202647913398418025000000 < (4443002079414648138334960791207458566675721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4443002079414648138334960791207458566675720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G033082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G033082P04LogPositive.lo = N3.frac (263865443903) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G033082P04LogPositive.hi = N3.frac (65966360977) (68719476736) := rfl
  have hBridge11 : q11EdgeS003G033082P04LogValue.lo = N3.frac (263865443903) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G033082P04LogValue.hi = N3.frac (65966360977) (68719476736) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (263865443903 : Int) * 274877906944 = (263865443903 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G033082P04LogPositive.lo = q11EdgeS003G033082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (65966360977 : Int) * 68719476736 = (65966360977 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS003G033082P04LogPositive.hi = q11EdgeS003G033082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G033082P04AtanMagnitude : Rat := ((2021583679342846119811 : Rat) / 596826194825000000000)
def q11EdgeS003G033082P04AtanReduced : Rat := ((596826194825000000000 : Rat) / 2021583679342846119811)
def q11EdgeS003G033082P04AtanRatio : Rat := ((365721099957153880189 : Rat) / 8683160912196384479244)
def q11EdgeS003G033082P04AtanDown : Rat := ((23154851441 : Rat) / 549755813888)
def q11EdgeS003G033082P04AtanUp : Rat := ((46309702883 : Rat) / 1099511627776)
def q11EdgeS003G033082P04AtanIndex : Nat := 1
theorem q11EdgeS003G033082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G033082P04AtanArgument = q11EdgeS003G033082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G033082P04AtanArgument = N3.frac (2021583679342846119811) (596826194825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (596826194825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596826194824999999999 rfl
  have hInt5 : (0 : Int) * 596826194825000000000 ≤ (2021583679342846119811 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2021583679342846119811 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G033082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G033082P04AtanMagnitude = N3.frac (2021583679342846119811) (596826194825000000000) := rfl
  have hInt8 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2021583679342846119811 : Int) * 596826194825000000000 = (2021583679342846119811 : Int) * 596826194825000000000 := rfl
  have hBridge11 : q11EdgeS003G033082P04AtanArgument = q11EdgeS003G033082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G033082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G033082P04AtanMagnitude = q11EdgeS003G033082P04AtanReduced := by
  have hBridge1 : q11EdgeS003G033082P04AtanMagnitude = N3.frac (2021583679342846119811) (596826194825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (596826194825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596826194824999999999 rfl
  have hInt5 : (1 : Int) * 596826194825000000000 < (2021583679342846119811 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1424757484517846119810 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G033082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2021583679342846119811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2021583679342846119811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 596826194825000000000 * (2021583679342846119811 : Int) = (596826194825000000000 : Int) * 1 * (2021583679342846119811 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G033082P04AtanMagnitude) = N3.frac (596826194825000000000) (2021583679342846119811) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G033082P04AtanReduced = N3.frac (596826194825000000000) (2021583679342846119811) := rfl
  have hInt14 : (2021583679342846119811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2021583679342846119811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (596826194825000000000 : Int) * 2021583679342846119811 = (596826194825000000000 : Int) * 2021583679342846119811 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G033082P04AtanMagnitude) = q11EdgeS003G033082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G033082P04AtanIndex_exact : atIdx q11EdgeS003G033082P04AtanReduced = q11EdgeS003G033082P04AtanIndex := by
  have hBridge1 : q11EdgeS003G033082P04AtanReduced = N3.frac (596826194825000000000) (2021583679342846119811) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2021583679342846119811 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2021583679342846119810 rfl
  have hInt12 : (1 : Int) * 2021583679342846119811 ≤ (596826194825000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2753025879257153880189 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G033082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2021583679342846119811 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2021583679342846119810 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (596826194825000000000 : Int) * 8 < (3 : Int) * 2021583679342846119811 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1290141479428538359432 rfl
  have hBridge25 : q11EdgeS003G033082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G033082P04AtanIndex]
theorem q11EdgeS003G033082P04AtanRatio_exact : (q11EdgeS003G033082P04AtanReduced - (q11EdgeS003G033082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G033082P04AtanReduced * ((q11EdgeS003G033082P04AtanIndex : Rat) / 4)) = q11EdgeS003G033082P04AtanRatio := by
  have hBridge1 : q11EdgeS003G033082P04AtanReduced = N3.frac (596826194825000000000) (2021583679342846119811) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G033082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G033082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G033082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G033082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2021583679342846119811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8086334717371384479244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((596826194825000000000 : Int) * 4 - (1 : Int) * 2021583679342846119811) * (8086334717371384479244 : Int) = (365721099957153880189 : Int) * 2021583679342846119811 * 4 := rfl
  have hBridge16 : (q11EdgeS003G033082P04AtanReduced - ((q11EdgeS003G033082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (365721099957153880189) (8086334717371384479244) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2021583679342846119811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2021583679342846119811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (596826194825000000000 : Int) * (1 : Int) * (2021583679342846119811 : Int) = (149206548706250000000 : Int) * 2021583679342846119811 * 4 := rfl
  have hBridge22 : (q11EdgeS003G033082P04AtanReduced * ((q11EdgeS003G033082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (149206548706250000000) (2021583679342846119811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2021583679342846119811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2021583679342846119811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2021583679342846119811 + (149206548706250000000 : Int) * 1) * (2021583679342846119811 : Int) = (2170790228049096119811 : Int) * 1 * 2021583679342846119811 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G033082P04AtanReduced * ((q11EdgeS003G033082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2170790228049096119811) (2021583679342846119811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8086334717371384479244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2021583679342846119811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8683160912196384479244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2170790228049096119811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (365721099957153880189 : Int) * 2021583679342846119811 * (8683160912196384479244 : Int) = (365721099957153880189 : Int) * 8086334717371384479244 * (2170790228049096119811 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G033082P04AtanReduced - ((q11EdgeS003G033082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G033082P04AtanReduced * ((q11EdgeS003G033082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (365721099957153880189) (8683160912196384479244) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G033082P04AtanRatio = N3.frac (365721099957153880189) (8683160912196384479244) := rfl
  have hInt35 : (8683160912196384479244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8683160912196384479244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (365721099957153880189 : Int) * 8683160912196384479244 = (365721099957153880189 : Int) * 8683160912196384479244 := rfl
  have hBridge38 : ((q11EdgeS003G033082P04AtanReduced - ((q11EdgeS003G033082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G033082P04AtanReduced * ((q11EdgeS003G033082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G033082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G033082P04AtanDown_exact : rdn q11EdgeS003G033082P04AtanRatio = q11EdgeS003G033082P04AtanDown := by
  have hBridge1 : q11EdgeS003G033082P04AtanRatio = N3.frac (365721099957153880189) (8683160912196384479244) := rfl
  have hInt2 : 0 < (8683160912196384479244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (46309702882 : Int) * 8683160912196384479244 ≤ (365721099957153880189 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5508811394295932548456 rfl
  have hInt4 : (365721099957153880189 : Int) * 1099511627776 < ((46309702882 : Int)+1) * 8683160912196384479244 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3174349517900451930787 rfl
  have hBridge5 : (rdn q11EdgeS003G033082P04AtanRatio) = N3.frac (46309702882) 1099511627776 := root129_rdn_cert (46309702882 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G033082P04AtanDown = N3.frac (23154851441) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46309702882 : Int) * 549755813888 = (23154851441 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G033082P04AtanRatio) = q11EdgeS003G033082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G033082P04AtanUp_exact : rup q11EdgeS003G033082P04AtanRatio = q11EdgeS003G033082P04AtanUp := by
  have hBridge1 : q11EdgeS003G033082P04AtanRatio = N3.frac (365721099957153880189) (8683160912196384479244) := rfl
  have hInt2 : 0 < (8683160912196384479244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((46309702883 : Int)-1) * 8683160912196384479244 < (365721099957153880189 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5508811394295932548455 rfl
  have hInt4 : (365721099957153880189 : Int) * 1099511627776 ≤ (46309702883 : Int) * 8683160912196384479244 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3174349517900451930788 rfl
  have hBridge5 : (rup q11EdgeS003G033082P04AtanRatio) = N3.frac (46309702883) 1099511627776 := root129_rup_cert (46309702883 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G033082P04AtanUp = N3.frac (46309702883) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46309702883 : Int) * 1099511627776 = (46309702883 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G033082P04AtanRatio) = q11EdgeS003G033082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G033082P04AtanH0 : Rat := ((8732627551181692670891527952556662319996147456875871236551860442677694404592056929951578837681873162486314498155111172517 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G033082P04AtanH1 : Rat := ((9626728364457379554883624687288502205007667491716452896382419158207729798763131828210207412278203 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G033082P04AtanH2 : Rat := ((19107432268516124616389155798542541085131300711509115728425415870569292517 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G033082P04AtanH3 : Rat := ((9030582369626962609995197271355745213107782193279 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G033082P04AtanH4 : Rat := ((3319720679632937212453655 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G033082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G033082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G033082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G033082P04AtanP1 : Rat := ((536147145254779776481 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G033082P04AtanP2 : Rat := ((287453761364849924592965327993708320743361 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G033082P04AtanP3 : Rat := ((154117513548512995493142824965720705300517135987648371344692641 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G033082P04AtanP4 : Rat := ((82629664922800087182744022824272568327233857266893857401000103602684421479625576321 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G033082P04AtanP5 : Rat := ((44301658961718279708510233436115409345870785620815086883058000241062160894027708149643553175635186306401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G033082P04AtanP6 : Rat := ((23752207982376086728033267699882891719649555835567838586057632355752901618040264745931862412959375277630961877488638759554881 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G033082P04AtanH6_exact : hsum (-q11EdgeS003G033082P04AtanDown ^ 2) 6 0 = q11EdgeS003G033082P04AtanH6 := by
  have hBridge1 : q11EdgeS003G033082P04AtanDown = N3.frac (23154851441) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23154851441 : Int) * (23154851441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (536147145254779776481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G033082P04AtanDown * q11EdgeS003G033082P04AtanDown) = N3.frac (536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P04AtanDown ^ 2) = (q11EdgeS003G033082P04AtanDown * q11EdgeS003G033082P04AtanDown) := pow_two q11EdgeS003G033082P04AtanDown
  have hBridge8 : (q11EdgeS003G033082P04AtanDown ^ 2) = N3.frac (536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P04AtanDown ^ 2)) = N3.frac (-536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G033082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G033082P04AtanH5_exact : hsum (-q11EdgeS003G033082P04AtanDown ^ 2) 5 1 = q11EdgeS003G033082P04AtanH5 := by
  have hBridge1 : q11EdgeS003G033082P04AtanDown = N3.frac (23154851441) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23154851441 : Int) * (23154851441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (536147145254779776481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G033082P04AtanDown * q11EdgeS003G033082P04AtanDown) = N3.frac (536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P04AtanDown ^ 2) = (q11EdgeS003G033082P04AtanDown * q11EdgeS003G033082P04AtanDown) := pow_two q11EdgeS003G033082P04AtanDown
  have hBridge8 : (q11EdgeS003G033082P04AtanDown ^ 2) = N3.frac (536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P04AtanDown ^ 2)) = N3.frac (-536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-536147145254779776481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P04AtanDown ^ 2)) * q11EdgeS003G033082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G033082P04AtanDown ^ 2)) * q11EdgeS003G033082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G033082P04AtanDown ^ 2)) * q11EdgeS003G033082P04AtanH6)) = q11EdgeS003G033082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P04AtanDown ^ 2) 5 0 q11EdgeS003G033082P04AtanH6 q11EdgeS003G033082P04AtanH5 q11EdgeS003G033082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9702629756f520e3 : q11EdgeS003G033082P04AtanH4 = N3.frac (3319720679632937212453655) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G033082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P04AtanH4_exact : hsum (-q11EdgeS003G033082P04AtanDown ^ 2) 4 2 = q11EdgeS003G033082P04AtanH4 := by
  have hBridge1 : q11EdgeS003G033082P04AtanDown = N3.frac (23154851441) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23154851441 : Int) * (23154851441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (536147145254779776481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G033082P04AtanDown * q11EdgeS003G033082P04AtanDown) = N3.frac (536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P04AtanDown ^ 2) = (q11EdgeS003G033082P04AtanDown * q11EdgeS003G033082P04AtanDown) := pow_two q11EdgeS003G033082P04AtanDown
  have hBridge8 : (q11EdgeS003G033082P04AtanDown ^ 2) = N3.frac (536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P04AtanDown ^ 2)) = N3.frac (-536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P04AtanH4 = N3.frac (3319720679632937212453655) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9702629756f520e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-536147145254779776481 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-536147145254779776481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P04AtanDown ^ 2)) * q11EdgeS003G033082P04AtanH5) = N3.frac (-536147145254779776481) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-536147145254779776481 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3319720679632937212453655 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G033082P04AtanDown ^ 2)) * q11EdgeS003G033082P04AtanH5)) = N3.frac (3319720679632937212453655) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3319720679632937212453655 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3319720679632937212453655 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G033082P04AtanDown ^ 2)) * q11EdgeS003G033082P04AtanH5)) = q11EdgeS003G033082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P04AtanDown ^ 2) 4 1 q11EdgeS003G033082P04AtanH5 q11EdgeS003G033082P04AtanH4 q11EdgeS003G033082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_53f8504bc891c465 : q11EdgeS003G033082P04AtanH3 = N3.frac (9030582369626962609995197271355745213107782193279) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G033082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P04AtanH3_exact : hsum (-q11EdgeS003G033082P04AtanDown ^ 2) 3 3 = q11EdgeS003G033082P04AtanH3 := by
  have hBridge1 : q11EdgeS003G033082P04AtanDown = N3.frac (23154851441) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23154851441 : Int) * (23154851441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (536147145254779776481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G033082P04AtanDown * q11EdgeS003G033082P04AtanDown) = N3.frac (536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P04AtanDown ^ 2) = (q11EdgeS003G033082P04AtanDown * q11EdgeS003G033082P04AtanDown) := pow_two q11EdgeS003G033082P04AtanDown
  have hBridge8 : (q11EdgeS003G033082P04AtanDown ^ 2) = N3.frac (536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P04AtanDown ^ 2)) = N3.frac (-536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P04AtanH3 = N3.frac (9030582369626962609995197271355745213107782193279) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_53f8504bc891c465
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P04AtanH4 = N3.frac (3319720679632937212453655) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9702629756f520e3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-536147145254779776481 : Int) * (3319720679632937212453655 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1779858765428456627157518725179424430471488055 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P04AtanDown ^ 2)) * q11EdgeS003G033082P04AtanH4) = N3.frac (-1779858765428456627157518725179424430471488055) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1779858765428456627157518725179424430471488055 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9030582369626962609995197271355745213107782193279 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G033082P04AtanDown ^ 2)) * q11EdgeS003G033082P04AtanH4)) = N3.frac (9030582369626962609995197271355745213107782193279) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9030582369626962609995197271355745213107782193279 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9030582369626962609995197271355745213107782193279 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G033082P04AtanDown ^ 2)) * q11EdgeS003G033082P04AtanH4)) = q11EdgeS003G033082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P04AtanDown ^ 2) 3 2 q11EdgeS003G033082P04AtanH4 q11EdgeS003G033082P04AtanH3 q11EdgeS003G033082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2c3880cdc4794cae : q11EdgeS003G033082P04AtanH2 = N3.frac (19107432268516124616389155798542541085131300711509115728425415870569292517) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G033082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P04AtanH2_exact : hsum (-q11EdgeS003G033082P04AtanDown ^ 2) 2 4 = q11EdgeS003G033082P04AtanH2 := by
  have hBridge1 : q11EdgeS003G033082P04AtanDown = N3.frac (23154851441) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23154851441 : Int) * (23154851441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (536147145254779776481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G033082P04AtanDown * q11EdgeS003G033082P04AtanDown) = N3.frac (536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P04AtanDown ^ 2) = (q11EdgeS003G033082P04AtanDown * q11EdgeS003G033082P04AtanDown) := pow_two q11EdgeS003G033082P04AtanDown
  have hBridge8 : (q11EdgeS003G033082P04AtanDown ^ 2) = N3.frac (536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P04AtanDown ^ 2)) = N3.frac (-536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P04AtanH2 = N3.frac (19107432268516124616389155798542541085131300711509115728425415870569292517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2c3880cdc4794cae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P04AtanH3 = N3.frac (9030582369626962609995197271355745213107782193279) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_53f8504bc891c465
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-536147145254779776481 : Int) * (9030582369626962609995197271355745213107782193279 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-4841720957463640475997490337874693812634671869439160497020255560471199 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P04AtanDown ^ 2)) * q11EdgeS003G033082P04AtanH3) = N3.frac (-4841720957463640475997490337874693812634671869439160497020255560471199) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-4841720957463640475997490337874693812634671869439160497020255560471199 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19107432268516124616389155798542541085131300711509115728425415870569292517 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G033082P04AtanDown ^ 2)) * q11EdgeS003G033082P04AtanH3)) = N3.frac (19107432268516124616389155798542541085131300711509115728425415870569292517) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19107432268516124616389155798542541085131300711509115728425415870569292517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19107432268516124616389155798542541085131300711509115728425415870569292517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G033082P04AtanDown ^ 2)) * q11EdgeS003G033082P04AtanH3)) = q11EdgeS003G033082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P04AtanDown ^ 2) 2 3 q11EdgeS003G033082P04AtanH3 q11EdgeS003G033082P04AtanH2 q11EdgeS003G033082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_70e6182c5deced9e : q11EdgeS003G033082P04AtanH1 = N3.frac (9626728364457379554883624687288502205007667491716452896382419158207729798763131828210207412278203) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G033082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P04AtanH1_exact : hsum (-q11EdgeS003G033082P04AtanDown ^ 2) 1 5 = q11EdgeS003G033082P04AtanH1 := by
  have hBridge1 : q11EdgeS003G033082P04AtanDown = N3.frac (23154851441) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23154851441 : Int) * (23154851441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (536147145254779776481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G033082P04AtanDown * q11EdgeS003G033082P04AtanDown) = N3.frac (536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P04AtanDown ^ 2) = (q11EdgeS003G033082P04AtanDown * q11EdgeS003G033082P04AtanDown) := pow_two q11EdgeS003G033082P04AtanDown
  have hBridge8 : (q11EdgeS003G033082P04AtanDown ^ 2) = N3.frac (536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P04AtanDown ^ 2)) = N3.frac (-536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P04AtanH1 = N3.frac (9626728364457379554883624687288502205007667491716452896382419158207729798763131828210207412278203) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_70e6182c5deced9e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P04AtanH2 = N3.frac (19107432268516124616389155798542541085131300711509115728425415870569292517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2c3880cdc4794cae
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-536147145254779776481 : Int) * (19107432268516124616389155798542541085131300711509115728425415870569292517 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-10244395263913980922039651093656749547503302509851593027084970833925604661242528338703565892677 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P04AtanDown ^ 2)) * q11EdgeS003G033082P04AtanH2) = N3.frac (-10244395263913980922039651093656749547503302509851593027084970833925604661242528338703565892677) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-10244395263913980922039651093656749547503302509851593027084970833925604661242528338703565892677 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9626728364457379554883624687288502205007667491716452896382419158207729798763131828210207412278203 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G033082P04AtanDown ^ 2)) * q11EdgeS003G033082P04AtanH2)) = N3.frac (9626728364457379554883624687288502205007667491716452896382419158207729798763131828210207412278203) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9626728364457379554883624687288502205007667491716452896382419158207729798763131828210207412278203 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9626728364457379554883624687288502205007667491716452896382419158207729798763131828210207412278203 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G033082P04AtanDown ^ 2)) * q11EdgeS003G033082P04AtanH2)) = q11EdgeS003G033082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P04AtanDown ^ 2) 1 4 q11EdgeS003G033082P04AtanH2 q11EdgeS003G033082P04AtanH1 q11EdgeS003G033082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2d385e5c64cea73f : q11EdgeS003G033082P04AtanH0 = N3.frac (8732627551181692670891527952556662319996147456875871236551860442677694404592056929951578837681873162486314498155111172517) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G033082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P04AtanH0_exact : hsum (-q11EdgeS003G033082P04AtanDown ^ 2) 0 6 = q11EdgeS003G033082P04AtanH0 := by
  have hBridge1 : q11EdgeS003G033082P04AtanDown = N3.frac (23154851441) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23154851441 : Int) * (23154851441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (536147145254779776481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G033082P04AtanDown * q11EdgeS003G033082P04AtanDown) = N3.frac (536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P04AtanDown ^ 2) = (q11EdgeS003G033082P04AtanDown * q11EdgeS003G033082P04AtanDown) := pow_two q11EdgeS003G033082P04AtanDown
  have hBridge8 : (q11EdgeS003G033082P04AtanDown ^ 2) = N3.frac (536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P04AtanDown ^ 2)) = N3.frac (-536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P04AtanH0 = N3.frac (8732627551181692670891527952556662319996147456875871236551860442677694404592056929951578837681873162486314498155111172517) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2d385e5c64cea73f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P04AtanH1 = N3.frac (9626728364457379554883624687288502205007667491716452896382419158207729798763131828210207412278203) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_70e6182c5deced9e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-536147145254779776481 : Int) * (9626728364457379554883624687288502205007667491716452896382419158207729798763131828210207412278203 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-5161342930747039223471980051185477418335523742546216532353102647836855455164495235648847001405730018963324975328343643 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P04AtanDown ^ 2)) * q11EdgeS003G033082P04AtanH1) = N3.frac (-5161342930747039223471980051185477418335523742546216532353102647836855455164495235648847001405730018963324975328343643) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-5161342930747039223471980051185477418335523742546216532353102647836855455164495235648847001405730018963324975328343643 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8732627551181692670891527952556662319996147456875871236551860442677694404592056929951578837681873162486314498155111172517 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G033082P04AtanDown ^ 2)) * q11EdgeS003G033082P04AtanH1)) = N3.frac (8732627551181692670891527952556662319996147456875871236551860442677694404592056929951578837681873162486314498155111172517) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8732627551181692670891527952556662319996147456875871236551860442677694404592056929951578837681873162486314498155111172517 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8732627551181692670891527952556662319996147456875871236551860442677694404592056929951578837681873162486314498155111172517 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G033082P04AtanDown ^ 2)) * q11EdgeS003G033082P04AtanH1)) = q11EdgeS003G033082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P04AtanDown ^ 2) 0 5 q11EdgeS003G033082P04AtanH1 q11EdgeS003G033082P04AtanH0 q11EdgeS003G033082P04AtanH1_exact hBridge33
theorem q11EdgeS003G033082P04AtanP0_exact : (q11EdgeS003G033082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G033082P04AtanP0 := by
  have hBridge1 : q11EdgeS003G033082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G033082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3157995a6abfe976 : q11EdgeS003G033082P04AtanP1 = N3.frac (536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G033082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P04AtanP1_exact : (q11EdgeS003G033082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G033082P04AtanP1 := by
  have hBridge1 : q11EdgeS003G033082P04AtanP1 = N3.frac (536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3157995a6abfe976
  have hBridge2 : q11EdgeS003G033082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G033082P04AtanDown = N3.frac (23154851441) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23154851441 : Int) * (23154851441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (536147145254779776481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G033082P04AtanDown * q11EdgeS003G033082P04AtanDown) = N3.frac (536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P04AtanDown ^ 2) = (q11EdgeS003G033082P04AtanDown * q11EdgeS003G033082P04AtanDown) := pow_two q11EdgeS003G033082P04AtanDown
  have hBridge10 : (q11EdgeS003G033082P04AtanDown ^ 2) = N3.frac (536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (536147145254779776481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (536147145254779776481 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P04AtanP0 * (q11EdgeS003G033082P04AtanDown ^ 2)) = N3.frac (536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (536147145254779776481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (536147145254779776481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P04AtanP0 * (q11EdgeS003G033082P04AtanDown ^ 2)) = q11EdgeS003G033082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P04AtanDown ^ 2) 0 q11EdgeS003G033082P04AtanP0 q11EdgeS003G033082P04AtanP1 q11EdgeS003G033082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cab980a2f4c4b448 : q11EdgeS003G033082P04AtanP2 = N3.frac (287453761364849924592965327993708320743361) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G033082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P04AtanP2_exact : (q11EdgeS003G033082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G033082P04AtanP2 := by
  have hBridge1 : q11EdgeS003G033082P04AtanP2 = N3.frac (287453761364849924592965327993708320743361) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cab980a2f4c4b448
  have hBridge2 : q11EdgeS003G033082P04AtanP1 = N3.frac (536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3157995a6abfe976
  have hBridge3 : q11EdgeS003G033082P04AtanDown = N3.frac (23154851441) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23154851441 : Int) * (23154851441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (536147145254779776481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G033082P04AtanDown * q11EdgeS003G033082P04AtanDown) = N3.frac (536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P04AtanDown ^ 2) = (q11EdgeS003G033082P04AtanDown * q11EdgeS003G033082P04AtanDown) := pow_two q11EdgeS003G033082P04AtanDown
  have hBridge10 : (q11EdgeS003G033082P04AtanDown ^ 2) = N3.frac (536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (536147145254779776481 : Int) * (536147145254779776481 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (287453761364849924592965327993708320743361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P04AtanP1 * (q11EdgeS003G033082P04AtanDown ^ 2)) = N3.frac (287453761364849924592965327993708320743361) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (287453761364849924592965327993708320743361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (287453761364849924592965327993708320743361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P04AtanP1 * (q11EdgeS003G033082P04AtanDown ^ 2)) = q11EdgeS003G033082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P04AtanDown ^ 2) 1 q11EdgeS003G033082P04AtanP1 q11EdgeS003G033082P04AtanP2 q11EdgeS003G033082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_796c83f8f89d918c : q11EdgeS003G033082P04AtanP3 = N3.frac (154117513548512995493142824965720705300517135987648371344692641) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G033082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P04AtanP3_exact : (q11EdgeS003G033082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G033082P04AtanP3 := by
  have hBridge1 : q11EdgeS003G033082P04AtanP3 = N3.frac (154117513548512995493142824965720705300517135987648371344692641) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_796c83f8f89d918c
  have hBridge2 : q11EdgeS003G033082P04AtanP2 = N3.frac (287453761364849924592965327993708320743361) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cab980a2f4c4b448
  have hBridge3 : q11EdgeS003G033082P04AtanDown = N3.frac (23154851441) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23154851441 : Int) * (23154851441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (536147145254779776481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G033082P04AtanDown * q11EdgeS003G033082P04AtanDown) = N3.frac (536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P04AtanDown ^ 2) = (q11EdgeS003G033082P04AtanDown * q11EdgeS003G033082P04AtanDown) := pow_two q11EdgeS003G033082P04AtanDown
  have hBridge10 : (q11EdgeS003G033082P04AtanDown ^ 2) = N3.frac (536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (287453761364849924592965327993708320743361 : Int) * (536147145254779776481 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (154117513548512995493142824965720705300517135987648371344692641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P04AtanP2 * (q11EdgeS003G033082P04AtanDown ^ 2)) = N3.frac (154117513548512995493142824965720705300517135987648371344692641) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (154117513548512995493142824965720705300517135987648371344692641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (154117513548512995493142824965720705300517135987648371344692641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P04AtanP2 * (q11EdgeS003G033082P04AtanDown ^ 2)) = q11EdgeS003G033082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P04AtanDown ^ 2) 2 q11EdgeS003G033082P04AtanP2 q11EdgeS003G033082P04AtanP3 q11EdgeS003G033082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_caca89a24977074c : q11EdgeS003G033082P04AtanP4 = N3.frac (82629664922800087182744022824272568327233857266893857401000103602684421479625576321) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G033082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P04AtanP4_exact : (q11EdgeS003G033082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G033082P04AtanP4 := by
  have hBridge1 : q11EdgeS003G033082P04AtanP4 = N3.frac (82629664922800087182744022824272568327233857266893857401000103602684421479625576321) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_caca89a24977074c
  have hBridge2 : q11EdgeS003G033082P04AtanP3 = N3.frac (154117513548512995493142824965720705300517135987648371344692641) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_796c83f8f89d918c
  have hBridge3 : q11EdgeS003G033082P04AtanDown = N3.frac (23154851441) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23154851441 : Int) * (23154851441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (536147145254779776481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G033082P04AtanDown * q11EdgeS003G033082P04AtanDown) = N3.frac (536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P04AtanDown ^ 2) = (q11EdgeS003G033082P04AtanDown * q11EdgeS003G033082P04AtanDown) := pow_two q11EdgeS003G033082P04AtanDown
  have hBridge10 : (q11EdgeS003G033082P04AtanDown ^ 2) = N3.frac (536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (154117513548512995493142824965720705300517135987648371344692641 : Int) * (536147145254779776481 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (82629664922800087182744022824272568327233857266893857401000103602684421479625576321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P04AtanP3 * (q11EdgeS003G033082P04AtanDown ^ 2)) = N3.frac (82629664922800087182744022824272568327233857266893857401000103602684421479625576321) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82629664922800087182744022824272568327233857266893857401000103602684421479625576321 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (82629664922800087182744022824272568327233857266893857401000103602684421479625576321 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P04AtanP3 * (q11EdgeS003G033082P04AtanDown ^ 2)) = q11EdgeS003G033082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P04AtanDown ^ 2) 3 q11EdgeS003G033082P04AtanP3 q11EdgeS003G033082P04AtanP4 q11EdgeS003G033082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d66a9953bc6b7fd7 : q11EdgeS003G033082P04AtanP5 = N3.frac (44301658961718279708510233436115409345870785620815086883058000241062160894027708149643553175635186306401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G033082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P04AtanP5_exact : (q11EdgeS003G033082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G033082P04AtanP5 := by
  have hBridge1 : q11EdgeS003G033082P04AtanP5 = N3.frac (44301658961718279708510233436115409345870785620815086883058000241062160894027708149643553175635186306401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d66a9953bc6b7fd7
  have hBridge2 : q11EdgeS003G033082P04AtanP4 = N3.frac (82629664922800087182744022824272568327233857266893857401000103602684421479625576321) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_caca89a24977074c
  have hBridge3 : q11EdgeS003G033082P04AtanDown = N3.frac (23154851441) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23154851441 : Int) * (23154851441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (536147145254779776481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G033082P04AtanDown * q11EdgeS003G033082P04AtanDown) = N3.frac (536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P04AtanDown ^ 2) = (q11EdgeS003G033082P04AtanDown * q11EdgeS003G033082P04AtanDown) := pow_two q11EdgeS003G033082P04AtanDown
  have hBridge10 : (q11EdgeS003G033082P04AtanDown ^ 2) = N3.frac (536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (82629664922800087182744022824272568327233857266893857401000103602684421479625576321 : Int) * (536147145254779776481 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (44301658961718279708510233436115409345870785620815086883058000241062160894027708149643553175635186306401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P04AtanP4 * (q11EdgeS003G033082P04AtanDown ^ 2)) = N3.frac (44301658961718279708510233436115409345870785620815086883058000241062160894027708149643553175635186306401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44301658961718279708510233436115409345870785620815086883058000241062160894027708149643553175635186306401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (44301658961718279708510233436115409345870785620815086883058000241062160894027708149643553175635186306401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P04AtanP4 * (q11EdgeS003G033082P04AtanDown ^ 2)) = q11EdgeS003G033082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P04AtanDown ^ 2) 4 q11EdgeS003G033082P04AtanP4 q11EdgeS003G033082P04AtanP5 q11EdgeS003G033082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e3616a24f476419e : q11EdgeS003G033082P04AtanP6 = N3.frac (23752207982376086728033267699882891719649555835567838586057632355752901618040264745931862412959375277630961877488638759554881) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G033082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P04AtanP6_exact : (q11EdgeS003G033082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G033082P04AtanP6 := by
  have hBridge1 : q11EdgeS003G033082P04AtanP6 = N3.frac (23752207982376086728033267699882891719649555835567838586057632355752901618040264745931862412959375277630961877488638759554881) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e3616a24f476419e
  have hBridge2 : q11EdgeS003G033082P04AtanP5 = N3.frac (44301658961718279708510233436115409345870785620815086883058000241062160894027708149643553175635186306401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d66a9953bc6b7fd7
  have hBridge3 : q11EdgeS003G033082P04AtanDown = N3.frac (23154851441) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23154851441 : Int) * (23154851441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (536147145254779776481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G033082P04AtanDown * q11EdgeS003G033082P04AtanDown) = N3.frac (536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P04AtanDown ^ 2) = (q11EdgeS003G033082P04AtanDown * q11EdgeS003G033082P04AtanDown) := pow_two q11EdgeS003G033082P04AtanDown
  have hBridge10 : (q11EdgeS003G033082P04AtanDown ^ 2) = N3.frac (536147145254779776481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44301658961718279708510233436115409345870785620815086883058000241062160894027708149643553175635186306401 : Int) * (536147145254779776481 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (23752207982376086728033267699882891719649555835567838586057632355752901618040264745931862412959375277630961877488638759554881 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P04AtanP5 * (q11EdgeS003G033082P04AtanDown ^ 2)) = N3.frac (23752207982376086728033267699882891719649555835567838586057632355752901618040264745931862412959375277630961877488638759554881) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23752207982376086728033267699882891719649555835567838586057632355752901618040264745931862412959375277630961877488638759554881 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (23752207982376086728033267699882891719649555835567838586057632355752901618040264745931862412959375277630961877488638759554881 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P04AtanP5 * (q11EdgeS003G033082P04AtanDown ^ 2)) = q11EdgeS003G033082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P04AtanDown ^ 2) 5 q11EdgeS003G033082P04AtanP5 q11EdgeS003G033082P04AtanP6 q11EdgeS003G033082P04AtanP5_exact hBridge19
def q11EdgeS003G033082P04AtanSeries : QI := ⟨((794456185684305937402761323121779378607781989252242052033470966083686597292521168483667733477409855896278183548565774497512029789726620939619519654251848519 : Rat) / (45045 * 2 ^ 507)), ((794456185701471366439820773235411164052254554103769829498192662717349812608981244295311853805144096536685677729596019798481014426374961633632176600242330809 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G033082P04AtanShifted : QI := ⟨((516708537778120604098343827294990508549765613956840894478390569761583432004462982536485042096195347108645819227655064799157925624400079612125344552368963259823244783377047 : Rat) / (4295825958251953125 * 2 ^ 507)), ((516708537779757626982217444407760427310195669775807681210157360983244974686889667859119934476304244638584995874468291080060557141085468387384063607944762307074213619443049 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G033082P04AtanPositive : QI := ⟨((2310607499629971002164873452548464970264197984268616947438253567565658486517297545594079033748779660572190983861597760483688126386713859665240908557413507241691035371297431 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2310607499631608025057746696121969856708633419109409857449536877400846021231113077332478717807297284013062588566810666498407999766590529165512456673115612900885802029950313 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G033082P04AtanValue : QI := ⟨((705734794703 : Rat) / 549755813888), ((44108424669 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_13e0819360c57b32 : q11EdgeS003G033082P04AtanSeries.lo = N3.frac (794456185684305937402761323121779378607781989252242052033470966083686597292521168483667733477409855896278183548565774497512029789726620939619519654251848519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G033082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3e4ce3618557aa0a : q11EdgeS003G033082P04AtanSeries.hi = N3.frac (794456185701471366439820773235411164052254554103769829498192662717349812608981244295311853805144096536685677729596019798481014426374961633632176600242330809) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G033082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P04AtanSeries_exact : atser q11EdgeS003G033082P04AtanRatio = q11EdgeS003G033082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G033082P04AtanRatio q11EdgeS003G033082P04AtanDown q11EdgeS003G033082P04AtanUp q11EdgeS003G033082P04AtanH0 q11EdgeS003G033082P04AtanP6 q11EdgeS003G033082P04AtanSeries
    q11EdgeS003G033082P04AtanDown_exact q11EdgeS003G033082P04AtanUp_exact q11EdgeS003G033082P04AtanH0_exact q11EdgeS003G033082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P04AtanDown = N3.frac (23154851441) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G033082P04AtanUp = N3.frac (46309702883) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G033082P04AtanH0 = N3.frac (8732627551181692670891527952556662319996147456875871236551860442677694404592056929951578837681873162486314498155111172517) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2d385e5c64cea73f
  have hBridge7 : q11EdgeS003G033082P04AtanP6 = N3.frac (23752207982376086728033267699882891719649555835567838586057632355752901618040264745931862412959375277630961877488638759554881) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e3616a24f476419e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (23154851441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23154851441 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G033082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (23154851441 : Int) * (8732627551181692670891527952556662319996147456875871236551860442677694404592056929951578837681873162486314498155111172517 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (202202693637195717793411834766948412154313198056290752459803297642366510182726026421643351309923225895975466400386067774470457046997 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G033082P04AtanDown * q11EdgeS003G033082P04AtanH0) = N3.frac (202202693637195717793411834766948412154313198056290752459803297642366510182726026421643351309923225895975466400386067774470457046997) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (23154851441 : Int) * (23752207982376086728033267699882891719649555835567838586057632355752901618040264745931862412959375277630961877488638759554881 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (549978847227652634378542083696572130865974485954207926337631971061653298670410855748361883280526127721713052695183872642807788841433521 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G033082P04AtanDown * q11EdgeS003G033082P04AtanP6) = N3.frac (549978847227652634378542083696572130865974485954207926337631971061653298670410855748361883280526127721713052695183872642807788841433521) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549978847227652634378542083696572130865974485954207926337631971061653298670410855748361883280526127721713052695183872642807788841433521 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (549978847227652634378542083696572130865974485954207926337631971061653298670410855748361883280526127721713052695183872642807788841433521 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G033082P04AtanDown * q11EdgeS003G033082P04AtanP6) / (13 : Rat)) = N3.frac (549978847227652634378542083696572130865974485954207926337631971061653298670410855748361883280526127721713052695183872642807788841433521) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((202202693637195717793411834766948412154313198056290752459803297642366510182726026421643351309923225895975466400386067774470457046997 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (549978847227652634378542083696572130865974485954207926337631971061653298670410855748361883280526127721713052695183872642807788841433521 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (794456185684305937402761323121779378607781989252242052033470966083686597292521168483667733477409855896278183548565774497512029789726620939619519654251848519 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G033082P04AtanDown * q11EdgeS003G033082P04AtanH0) - ((q11EdgeS003G033082P04AtanDown * q11EdgeS003G033082P04AtanP6) / (13 : Rat))) = N3.frac (794456185684305937402761323121779378607781989252242052033470966083686597292521168483667733477409855896278183548565774497512029789726620939619519654251848519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((202202693637195717793411834766948412154313198056290752459803297642366510182726026421643351309923225895975466400386067774470457046997 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (549978847227652634378542083696572130865974485954207926337631971061653298670410855748361883280526127721713052695183872642807788841433521 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (794456185684305941214114734409412134851078629269486918934674153746347526812310727940925093263357086232426034682611839608983484967350858354277496325386149049 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G033082P04AtanDown * q11EdgeS003G033082P04AtanH0) + ((q11EdgeS003G033082P04AtanDown * q11EdgeS003G033082P04AtanP6) / (13 : Rat))) = N3.frac (794456185684305941214114734409412134851078629269486918934674153746347526812310727940925093263357086232426034682611839608983484967350858354277496325386149049) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((46309702883 : Int) * 549755813888 - (23154851441 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G033082P04AtanUp - q11EdgeS003G033082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((794456185684305941214114734409412134851078629269486918934674153746347526812310727940925093263357086232426034682611839608983484967350858354277496325386149049 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (794456185701471366439820773235411164052254554103769829498192662717349812608981244295311853805144096536685677729596019798481014426374961633632176600242330809 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G033082P04AtanDown * q11EdgeS003G033082P04AtanH0) + ((q11EdgeS003G033082P04AtanDown * q11EdgeS003G033082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G033082P04AtanUp - q11EdgeS003G033082P04AtanDown)) = N3.frac (794456185701471366439820773235411164052254554103769829498192662717349812608981244295311853805144096536685677729596019798481014426374961633632176600242330809) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G033082P04AtanSeries.lo = N3.frac (794456185684305937402761323121779378607781989252242052033470966083686597292521168483667733477409855896278183548565774497512029789726620939619519654251848519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_13e0819360c57b32
  have hBridge52 : q11EdgeS003G033082P04AtanSeries.hi = N3.frac (794456185701471366439820773235411164052254554103769829498192662717349812608981244295311853805144096536685677729596019798481014426374961633632176600242330809) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e4ce3618557aa0a
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (794456185684305937402761323121779378607781989252242052033470966083686597292521168483667733477409855896278183548565774497512029789726620939619519654251848519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (794456185684305937402761323121779378607781989252242052033470966083686597292521168483667733477409855896278183548565774497512029789726620939619519654251848519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G033082P04AtanDown * q11EdgeS003G033082P04AtanH0) - ((q11EdgeS003G033082P04AtanDown * q11EdgeS003G033082P04AtanP6) / (13 : Rat))) = q11EdgeS003G033082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (794456185701471366439820773235411164052254554103769829498192662717349812608981244295311853805144096536685677729596019798481014426374961633632176600242330809 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (794456185701471366439820773235411164052254554103769829498192662717349812608981244295311853805144096536685677729596019798481014426374961633632176600242330809 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G033082P04AtanDown * q11EdgeS003G033082P04AtanH0) + ((q11EdgeS003G033082P04AtanDown * q11EdgeS003G033082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G033082P04AtanUp - q11EdgeS003G033082P04AtanDown)) = q11EdgeS003G033082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f7c9eccd434dd9fa : q11EdgeS003G033082P04AtanShifted.lo = N3.frac (516708537778120604098343827294990508549765613956840894478390569761583432004462982536485042096195347108645819227655064799157925624400079612125344552368963259823244783377047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G033082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9da508930e67a6c8 : q11EdgeS003G033082P04AtanShifted.hi = N3.frac (516708537779757626982217444407760427310195669775807681210157360983244974686889667859119934476304244638584995874468291080060557141085468387384063607944762307074213619443049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G033082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P04AtanShifted_exact : atanS q11EdgeS003G033082P04AtanReduced = q11EdgeS003G033082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G033082P04AtanReduced q11EdgeS003G033082P04AtanRatio q11EdgeS003G033082P04AtanIndex q11EdgeS003G033082P04AtanSeries q11EdgeS003G033082P04AtanShifted
    q11EdgeS003G033082P04AtanIndex_exact q11EdgeS003G033082P04AtanRatio_exact q11EdgeS003G033082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G033082P04AtanSeries.lo = N3.frac (794456185684305937402761323121779378607781989252242052033470966083686597292521168483667733477409855896278183548565774497512029789726620939619519654251848519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_13e0819360c57b32
  have hBridge9 : q11EdgeS003G033082P04AtanSeries.hi = N3.frac (794456185701471366439820773235411164052254554103769829498192662717349812608981244295311853805144096536685677729596019798481014426374961633632176600242330809) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e4ce3618557aa0a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (794456185684305937402761323121779378607781989252242052033470966083686597292521168483667733477409855896278183548565774497512029789726620939619519654251848519 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (516708537778120604098343827294990508549765613956840894478390569761583432004462982536485042096195347108645819227655064799157925624400079612125344552368963259823244783377047 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G033082P04AtanSeries.lo) = N3.frac (516708537778120604098343827294990508549765613956840894478390569761583432004462982536485042096195347108645819227655064799157925624400079612125344552368963259823244783377047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (794456185701471366439820773235411164052254554103769829498192662717349812608981244295311853805144096536685677729596019798481014426374961633632176600242330809 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (516708537779757626982217444407760427310195669775807681210157360983244974686889667859119934476304244638584995874468291080060557141085468387384063607944762307074213619443049 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G033082P04AtanSeries.hi) = N3.frac (516708537779757626982217444407760427310195669775807681210157360983244974686889667859119934476304244638584995874468291080060557141085468387384063607944762307074213619443049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G033082P04AtanShifted.lo = N3.frac (516708537778120604098343827294990508549765613956840894478390569761583432004462982536485042096195347108645819227655064799157925624400079612125344552368963259823244783377047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f7c9eccd434dd9fa
  have hBridge21 : q11EdgeS003G033082P04AtanShifted.hi = N3.frac (516708537779757626982217444407760427310195669775807681210157360983244974686889667859119934476304244638584995874468291080060557141085468387384063607944762307074213619443049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9da508930e67a6c8
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (516708537778120604098343827294990508549765613956840894478390569761583432004462982536485042096195347108645819227655064799157925624400079612125344552368963259823244783377047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (516708537778120604098343827294990508549765613956840894478390569761583432004462982536485042096195347108645819227655064799157925624400079612125344552368963259823244783377047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G033082P04AtanSeries.lo) = q11EdgeS003G033082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (516708537779757626982217444407760427310195669775807681210157360983244974686889667859119934476304244638584995874468291080060557141085468387384063607944762307074213619443049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (516708537779757626982217444407760427310195669775807681210157360983244974686889667859119934476304244638584995874468291080060557141085468387384063607944762307074213619443049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G033082P04AtanSeries.hi) = q11EdgeS003G033082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G033082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_420dac61e2722064 : q11EdgeS003G033082P04AtanPositive.lo = N3.frac (2310607499629971002164873452548464970264197984268616947438253567565658486517297545594079033748779660572190983861597760483688126386713859665240908557413507241691035371297431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G033082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0c8feced7b0ef433 : q11EdgeS003G033082P04AtanPositive.hi = N3.frac (2310607499631608025057746696121969856708633419109409857449536877400846021231113077332478717807297284013062588566810666498407999766590529165512456673115612900885802029950313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G033082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P04AtanPositive_exact : atanP q11EdgeS003G033082P04AtanMagnitude = q11EdgeS003G033082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G033082P04AtanMagnitude q11EdgeS003G033082P04AtanReduced q11EdgeS003G033082P04AtanShifted q11EdgeS003G033082P04AtanPositive
    q11EdgeS003G033082P04AtanReduced_exact q11EdgeS003G033082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P04AtanMagnitude = N3.frac (2021583679342846119811) (596826194825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (596826194825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596826194824999999999 rfl
  have hInt7 : (1 : Int) * 596826194825000000000 < (2021583679342846119811 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1424757484517846119810 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G033082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G033082P04AtanShifted.lo = N3.frac (516708537778120604098343827294990508549765613956840894478390569761583432004462982536485042096195347108645819227655064799157925624400079612125344552368963259823244783377047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f7c9eccd434dd9fa
  have hBridge24 : q11EdgeS003G033082P04AtanShifted.hi = N3.frac (516708537779757626982217444407760427310195669775807681210157360983244974686889667859119934476304244638584995874468291080060557141085468387384063607944762307074213619443049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9da508930e67a6c8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (516708537779757626982217444407760427310195669775807681210157360983244974686889667859119934476304244638584995874468291080060557141085468387384063607944762307074213619443049 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2310607499629971002164873452548464970264197984268616947438253567565658486517297545594079033748779660572190983861597760483688126386713859665240908557413507241691035371297431 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G033082P04AtanShifted.hi) = N3.frac (2310607499629971002164873452548464970264197984268616947438253567565658486517297545594079033748779660572190983861597760483688126386713859665240908557413507241691035371297431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (516708537778120604098343827294990508549765613956840894478390569761583432004462982536485042096195347108645819227655064799157925624400079612125344552368963259823244783377047 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2310607499631608025057746696121969856708633419109409857449536877400846021231113077332478717807297284013062588566810666498407999766590529165512456673115612900885802029950313 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G033082P04AtanShifted.lo) = N3.frac (2310607499631608025057746696121969856708633419109409857449536877400846021231113077332478717807297284013062588566810666498407999766590529165512456673115612900885802029950313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G033082P04AtanPositive.lo = N3.frac (2310607499629971002164873452548464970264197984268616947438253567565658486517297545594079033748779660572190983861597760483688126386713859665240908557413507241691035371297431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_420dac61e2722064
  have hBridge46 : q11EdgeS003G033082P04AtanPositive.hi = N3.frac (2310607499631608025057746696121969856708633419109409857449536877400846021231113077332478717807297284013062588566810666498407999766590529165512456673115612900885802029950313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0c8feced7b0ef433
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2310607499629971002164873452548464970264197984268616947438253567565658486517297545594079033748779660572190983861597760483688126386713859665240908557413507241691035371297431 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2310607499629971002164873452548464970264197984268616947438253567565658486517297545594079033748779660572190983861597760483688126386713859665240908557413507241691035371297431 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G033082P04AtanShifted.hi) = q11EdgeS003G033082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2310607499631608025057746696121969856708633419109409857449536877400846021231113077332478717807297284013062588566810666498407999766590529165512456673115612900885802029950313 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2310607499631608025057746696121969856708633419109409857449536877400846021231113077332478717807297284013062588566810666498407999766590529165512456673115612900885802029950313 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G033082P04AtanShifted.lo) = q11EdgeS003G033082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G033082P04AtanValue_exact : atanI q11EdgeS003G033082P04AtanArgument = q11EdgeS003G033082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G033082P04AtanArgument q11EdgeS003G033082P04AtanMagnitude q11EdgeS003G033082P04AtanPositive q11EdgeS003G033082P04AtanValue
    q11EdgeS003G033082P04AtanMagnitude_exact q11EdgeS003G033082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P04AtanArgument = N3.frac (2021583679342846119811) (596826194825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (596826194825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596826194824999999999 rfl
  have hInt7 : (0 : Int) * 596826194825000000000 ≤ (2021583679342846119811 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2021583679342846119811 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G033082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G033082P04AtanPositive.lo = N3.frac (2310607499629971002164873452548464970264197984268616947438253567565658486517297545594079033748779660572190983861597760483688126386713859665240908557413507241691035371297431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_420dac61e2722064
  have hBridge10 : q11EdgeS003G033082P04AtanPositive.hi = N3.frac (2310607499631608025057746696121969856708633419109409857449536877400846021231113077332478717807297284013062588566810666498407999766590529165512456673115612900885802029950313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0c8feced7b0ef433
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1411469589406 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2310607499629971002164873452548464970264197984268616947438253567565658486517297545594079033748779660572190983861597760483688126386713859665240908557413507241691035371297431 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1391170680027813454146987452520022932707386619405830447251305109004382146397903704708015382706127088018013970948135423590797088153604176150824027122218151962030907857043456 rfl
  have hInt13 : (2310607499629971002164873452548464970264197984268616947438253567565658486517297545594079033748779660572190983861597760483688126386713859665240908557413507241691035371297431 : Int) * 1099511627776 < ((1411469589406 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 408754612119180082654088351845201723195917103299367959026464174148576189283841477478470228973808858745434401690120721411768723871657146237935537395157848037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS003G033082P04AtanPositive.lo) = N3.frac (1411469589406) 1099511627776 := root129_rdn_cert (1411469589406 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1411469589408 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2310607499631608025057746696121969856708633419109409857449536877400846021231113077332478717807297284013062588566810666498407999766590529165512456673115612900885802029950313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1391171093530456428487200448166040215938678789726630564561532401263245428194986146986359958081943318900428523197828275153038960497485196477192241056821542237953751030693887 rfl
  have hInt17 : (2310607499631608025057746696121969856708633419109409857449536877400846021231113077332478717807297284013062588566810666498407999766590529165512456673115612900885802029950313 : Int) * 1099511627776 ≤ (1411469589408 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 408754198616537108313875356199184439964624932978567841716236881889712907486759035200125653597992627863019849440427869849526851527776125911567323460554457762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS003G033082P04AtanPositive.hi) = N3.frac (1411469589408) 1099511627776 := root129_rup_cert (1411469589408 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G033082P04AtanValue.lo = N3.frac (705734794703) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G033082P04AtanValue.hi = N3.frac (44108424669) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1411469589406 : Int) * 549755813888 = (705734794703 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G033082P04AtanPositive.lo) = q11EdgeS003G033082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1411469589408 : Int) * 34359738368 = (44108424669 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G033082P04AtanPositive.hi) = q11EdgeS003G033082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G033082P04 : EV := ⟨⟨((-240352004899 : Rat) / 1099511627776), ((-120176002441 : Rat) / 549755813888)⟩, ⟨((263865443903 : Rat) / 549755813888), ((65966360977 : Rat) / 137438953472)⟩, ⟨((705734794703 : Rat) / 549755813888), ((44108424669 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS003G033082P04AtU_exact : edge q11EdgeS003G033082P04U q11EdgeS003G033082Y = q11EdgeS003G033082P04 := by
  refine q11Edge082_exact q11EdgeS003G033082P04U q11EdgeS003G033082Y q11EdgeS003G033082P04LogArgument q11EdgeS003G033082P04AtanArgument q11EdgeS003G033082P04LogValue q11EdgeS003G033082P04AtanValue q11EdgeS003G033082P04
    q11EdgeS003G033082P04LogArgument_exact q11EdgeS003G033082P04AtanArgument_exact q11EdgeS003G033082P04LogValue_exact q11EdgeS003G033082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P04U = N3.frac (2021583679342846119811) (1304339391976398445000) := rfl
  have hBridge5 : q11EdgeS003G033082Y = N3.frac (119365238965000000) (260867878395279689) := rfl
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
  have hInt17 : 0 < (1304339391976398445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1304339391976398444999 rfl
  have hInt18 : (0 : Int) * 1304339391976398445000 ≤ (2021583679342846119811 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2021583679342846119811 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G033082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (260867878395279689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260867878395279688 rfl
  have hInt22 : (0 : Int) * 260867878395279689 ≤ (119365238965000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119365238965000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G033082P04LogValue.lo = N3.frac (263865443903) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G033082P04LogValue.hi = N3.frac (65966360977) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (263865443903 : Int) * (549755813888 : Int) = (263865443903 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P04LogValue.lo) = N3.frac (263865443903) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (65966360977 : Int) * (137438953472 : Int) = (65966360977 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P04LogValue.hi) = N3.frac (65966360977) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G033082P04AtanValue.lo = N3.frac (705734794703) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G033082P04AtanValue.hi = N3.frac (44108424669) (34359738368) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((263865443903 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-285890369985 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P04LogValue.lo) - (1 : Rat)) = N3.frac (-285890369985) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (143413632804432796803590520832000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2021583679342846119811 : Int) * (-285890369985 : Int) * (143413632804432796803590520832000 : Int) = (-115590261208592775771137685654567 : Int) * 1304339391976398445000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P04LogValue.lo) - (1 : Rat))) = N3.frac (-115590261208592775771137685654567) (143413632804432796803590520832000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2240838012569262450056101888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (119365238965000000 : Int) * (705734794703 : Int) * (2240838012569262450056101888 : Int) = (1316253162744356425037421875 : Int) * 260867878395279689 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G033082Y * q11EdgeS003G033082P04AtanValue.lo) = N3.frac (1316253162744356425037421875) (2240838012569262450056101888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (143413632804432796803590520832000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2240838012569262450056101888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (143413632804432796803590520832000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-115590261208592775771137685654567 : Int) * 2240838012569262450056101888 + (1316253162744356425037421875 : Int) * 143413632804432796803590520832000) * (143413632804432796803590520832000 : Int) = (-31350058792953964568742685654567 : Int) * 143413632804432796803590520832000 * 2240838012569262450056101888 := rfl
  have hBridge57 : ((q11EdgeS003G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P04AtanValue.lo)) = N3.frac (-31350058792953964568742685654567) (143413632804432796803590520832000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((65966360977 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-71472592495 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P04LogValue.hi) - (1 : Rat)) = N3.frac (-71472592495) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (35853408201108199200897630208000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2021583679342846119811 : Int) * (-71472592495 : Int) * (35853408201108199200897630208000 : Int) = (-28897565301642798022948709883689 : Int) * 1304339391976398445000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS003G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P04LogValue.hi) - (1 : Rat))) = N3.frac (-28897565301642798022948709883689) (35853408201108199200897630208000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (140052375785578903128506368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (119365238965000000 : Int) * (44108424669 : Int) * (140052375785578903128506368 : Int) = (82265822671638844181015625 : Int) * 260867878395279689 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS003G033082Y * q11EdgeS003G033082P04AtanValue.hi) = N3.frac (82265822671638844181015625) (140052375785578903128506368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (35853408201108199200897630208000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (140052375785578903128506368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (35853408201108199200897630208000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-28897565301642798022948709883689 : Int) * 140052375785578903128506368 + (82265822671638844181015625 : Int) * 35853408201108199200897630208000) * (35853408201108199200897630208000 : Int) = (-7837514697703253912608709883689 : Int) * 35853408201108199200897630208000 * 140052375785578903128506368 := rfl
  have hBridge77 : ((q11EdgeS003G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P04AtanValue.hi)) = N3.frac (-7837514697703253912608709883689) (35853408201108199200897630208000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (143413632804432796803590520832000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-240352004899 : Int) * 143413632804432796803590520832000 ≤ (-31350058792953964568742685654567 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80303343841960250055979337515008 rfl
  have hInt80 : (-31350058792953964568742685654567 : Int) * 1099511627776 < ((-240352004899 : Int)+1) * 143413632804432796803590520832000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63110288962472546747611183316991 rfl
  have hBridge81 : (rdn ((q11EdgeS003G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P04AtanValue.lo))) = N3.frac (-240352004899) 1099511627776 := root129_rdn_cert (-240352004899 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (35853408201108199200897630208000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-240352004882 : Int)-1) * 35853408201108199200897630208000 < (-7837514697703253912608709883689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34920862281240458966112283918335 rfl
  have hInt84 : (-7837514697703253912608709883689 : Int) * 1099511627776 ≤ (-240352004882 : Int) * 35853408201108199200897630208000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 932545919867740234785346289664 rfl
  have hBridge85 : (rup ((q11EdgeS003G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P04AtanValue.hi))) = N3.frac (-240352004882) 1099511627776 := root129_rup_cert (-240352004882 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G033082P04.g.lo = N3.frac (-240352004899) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-240352004899 : Int) * 1099511627776 = (-240352004899 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P04AtanValue.lo))) = q11EdgeS003G033082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G033082P04.g.hi = N3.frac (-120176002441) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-240352004882 : Int) * 549755813888 = (-120176002441 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P04AtanValue.hi))) = q11EdgeS003G033082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G033082P04.l.lo = N3.frac (263865443903) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (263865443903 : Int) * 549755813888 = (263865443903 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P04LogValue.lo) = q11EdgeS003G033082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G033082P04.l.hi = N3.frac (65966360977) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (65966360977 : Int) * 137438953472 = (65966360977 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P04LogValue.hi) = q11EdgeS003G033082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G033082P04.a.lo = N3.frac (705734794703) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (705734794703 : Int) * 549755813888 = (705734794703 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G033082P04AtanValue.lo = q11EdgeS003G033082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G033082P04.a.hi = N3.frac (44108424669) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (44108424669 : Int) * 34359738368 = (44108424669 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS003G033082P04AtanValue.hi = q11EdgeS003G033082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G033082P04_exact : edge (q11EdgeS003G033082X - pinnedEdge 4) q11EdgeS003G033082Y = q11EdgeS003G033082P04 := by
  rw [q11EdgeS003G033082P04U_exact]
  exact q11EdgeS003G033082P04AtU_exact

end Li2Lean.P0.Q11Data
end
