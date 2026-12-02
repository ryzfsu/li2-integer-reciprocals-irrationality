/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G015.Coordinates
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
def q11EdgeS002G015082P01U : Rat := ((5071430207641703937527 : Rat) / 2513461143104143302500)
def q11EdgeS002G015082P01LogArgument : Rat := ((25895883302361871046462946299615655918875729 : Rat) / 6317486917894386737285735342455606506250000)
def q11EdgeS002G015082P01AtanArgument : Rat := ((5071430207641703937527 : Rat) / 420093979225000000000)
theorem q11EdgeS002G015082P01U_exact : q11EdgeS002G015082X - pinnedEdge 1 = q11EdgeS002G015082P01U := by
  have hBridge1 : q11EdgeS002G015082X = N3.frac (12027956272611515351929) (5026922286208286605000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2513461143104143302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027956272611515351929 : Int) * 32 - (12 : Int) * 5026922286208286605000) * (2513461143104143302500 : Int) = (5071430207641703937527 : Int) * 5026922286208286605000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G015082X - pinnedEdge 1) = N3.frac (5071430207641703937527) (2513461143104143302500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G015082P01U = N3.frac (5071430207641703937527) (2513461143104143302500) := rfl
  have hInt9 : (2513461143104143302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2513461143104143302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5071430207641703937527 : Int) * 2513461143104143302500 = (5071430207641703937527 : Int) * 2513461143104143302500 := rfl
  have hBridge12 : (q11EdgeS002G015082X - pinnedEdge 1) = q11EdgeS002G015082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G015082P01LogArgument_exact : q11EdgeS002G015082P01U ^ 2 + q11EdgeS002G015082Y ^ 2 = q11EdgeS002G015082P01LogArgument := by
  have hBridge1 : q11EdgeS002G015082P01U = N3.frac (5071430207641703937527) (2513461143104143302500) := rfl
  have hInt2 : (2513461143104143302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2513461143104143302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6317486917894386737285735342455606506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5071430207641703937527 : Int) * (5071430207641703937527 : Int) * (6317486917894386737285735342455606506250000 : Int) = (25719404350980776314862321299615655918875729 : Int) * 2513461143104143302500 * 2513461143104143302500 := rfl
  have hBridge6 : (q11EdgeS002G015082P01U * q11EdgeS002G015082P01U) = N3.frac (25719404350980776314862321299615655918875729) (6317486917894386737285735342455606506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P01U ^ 2) = (q11EdgeS002G015082P01U * q11EdgeS002G015082P01U) := pow_two q11EdgeS002G015082P01U
  have hBridge8 : (q11EdgeS002G015082P01U ^ 2) = N3.frac (25719404350980776314862321299615655918875729) (6317486917894386737285735342455606506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082Y = N3.frac (168037591690000000) (1005384457241657321) := rfl
  have hInt10 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1010797906863101877965717654792897041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (168037591690000000 : Int) * (168037591690000000 : Int) * (1010797906863101877965717654792897041 : Int) = (28236632220975157056100000000000000 : Int) * 1005384457241657321 * 1005384457241657321 := rfl
  have hBridge14 : (q11EdgeS002G015082Y * q11EdgeS002G015082Y) = N3.frac (28236632220975157056100000000000000) (1010797906863101877965717654792897041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G015082Y ^ 2) = (q11EdgeS002G015082Y * q11EdgeS002G015082Y) := pow_two q11EdgeS002G015082Y
  have hBridge16 : (q11EdgeS002G015082Y ^ 2) = N3.frac (28236632220975157056100000000000000) (1010797906863101877965717654792897041) := hBridge15.trans hBridge14
  have hInt17 : (6317486917894386737285735342455606506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1010797906863101877965717654792897041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6317486917894386737285735342455606506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25719404350980776314862321299615655918875729 : Int) * 1010797906863101877965717654792897041 + (28236632220975157056100000000000000 : Int) * 6317486917894386737285735342455606506250000) * (6317486917894386737285735342455606506250000 : Int) = (25895883302361871046462946299615655918875729 : Int) * 6317486917894386737285735342455606506250000 * 1010797906863101877965717654792897041 := rfl
  have hBridge21 : ((q11EdgeS002G015082P01U ^ 2) + (q11EdgeS002G015082Y ^ 2)) = N3.frac (25895883302361871046462946299615655918875729) (6317486917894386737285735342455606506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G015082P01LogArgument = N3.frac (25895883302361871046462946299615655918875729) (6317486917894386737285735342455606506250000) := rfl
  have hInt23 : (6317486917894386737285735342455606506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6317486917894386737285735342455606506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25895883302361871046462946299615655918875729 : Int) * 6317486917894386737285735342455606506250000 = (25895883302361871046462946299615655918875729 : Int) * 6317486917894386737285735342455606506250000 := rfl
  have hBridge26 : ((q11EdgeS002G015082P01U ^ 2) + (q11EdgeS002G015082Y ^ 2)) = q11EdgeS002G015082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G015082P01AtanArgument_exact : q11EdgeS002G015082P01U / q11EdgeS002G015082Y = q11EdgeS002G015082P01AtanArgument := by
  have hBridge1 : q11EdgeS002G015082P01U = N3.frac (5071430207641703937527) (2513461143104143302500) := rfl
  have hBridge2 : q11EdgeS002G015082Y = N3.frac (168037591690000000) (1005384457241657321) := rfl
  have hInt3 : (2513461143104143302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (420093979225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (168037591690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5071430207641703937527 : Int) * 1005384457241657321 * (420093979225000000000 : Int) = (5071430207641703937527 : Int) * 2513461143104143302500 * (168037591690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G015082P01U / q11EdgeS002G015082Y) = N3.frac (5071430207641703937527) (420093979225000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G015082P01AtanArgument = N3.frac (5071430207641703937527) (420093979225000000000) := rfl
  have hInt10 : (420093979225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (420093979225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5071430207641703937527 : Int) * 420093979225000000000 = (5071430207641703937527 : Int) * 420093979225000000000 := rfl
  have hBridge13 : (q11EdgeS002G015082P01U / q11EdgeS002G015082Y) = q11EdgeS002G015082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G015082P01LogK : Int := 2
def q11EdgeS002G015082P01LogDown : Rat := ((563373244229 : Rat) / 549755813888)
def q11EdgeS002G015082P01LogUp : Rat := ((1126746488459 : Rat) / 1099511627776)
def q11EdgeS002G015082P01LogY : Rat := ((13617430341 : Rat) / 1113129058117)
theorem q11EdgeS002G015082P01LogK_exact : logRed q11EdgeS002G015082P01LogArgument = q11EdgeS002G015082P01LogK := by
  have hBridge1 : q11EdgeS002G015082P01LogArgument = N3.frac (25895883302361871046462946299615655918875729) (6317486917894386737285735342455606506250000) := rfl
  have hInt2 : (6317486917894386737285735342455606506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1809378346406350963696870868838955702114369 : Int) * 25895883302361871046462946299615655918875729 + (-7416786313500786938176322026657963609660825 : Int) * 6317486917894386737285735342455606506250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G015082P01LogArgument.num = (25895883302361871046462946299615655918875729 : Int) ∧ q11EdgeS002G015082P01LogArgument.den = (6317486917894386737285735342455606506250000 : Nat) := N3.canonical hInt2 (1809378346406350963696870868838955702114369) (-7416786313500786938176322026657963609660825) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25895883302361871046462946299615655918875729 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25895883302361871046462946299615655918875729 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25895883302361871046462946299615655918875729 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6317486917894386737285735342455606506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6317486917894386737285735342455606506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6317486917894386737285735342455606506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6317486917894386737285735342455606506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25895883302361871046462946299615655918875729 : Int) * 1 * (25269947671577546949142941369822426025000000 : Int) = (25895883302361871046462946299615655918875729 : Int) * 6317486917894386737285735342455606506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G015082P01LogArgument / pow2z (2 : Int)) = N3.frac (25895883302361871046462946299615655918875729) (25269947671577546949142941369822426025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25269947671577546949142941369822426025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25269947671577546949142941369822426024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25895883302361871046462946299615655918875729 : Int) * 3 ≤ (4 : Int) * 25269947671577546949142941369822426025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23392140779224574657182926580442736343372813 rfl
  have hBridge42 : (q11EdgeS002G015082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25269947671577546949142941369822426025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25269947671577546949142941369822426024999999 rfl
  have hInt45 : (2 : Int) * 25269947671577546949142941369822426025000000 ≤ (25895883302361871046462946299615655918875729 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27147754563930519241102956159202115706627187 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G015082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G015082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G015082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25895883302361871046462946299615655918875729 : Int) - (Nat.log2 6317486917894386737285735342455606506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G015082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G015082P01LogDown_exact : rdn (q11EdgeS002G015082P01LogArgument / pow2z q11EdgeS002G015082P01LogK) = q11EdgeS002G015082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G015082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G015082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G015082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P01LogArgument = N3.frac (25895883302361871046462946299615655918875729) (6317486917894386737285735342455606506250000) := rfl
  have hInt10 : (6317486917894386737285735342455606506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25895883302361871046462946299615655918875729 : Int) * 1 * (25269947671577546949142941369822426025000000 : Int) = (25895883302361871046462946299615655918875729 : Int) * 6317486917894386737285735342455606506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P01LogArgument / pow2z q11EdgeS002G015082P01LogK) = N3.frac (25895883302361871046462946299615655918875729) (25269947671577546949142941369822426025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25269947671577546949142941369822426025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1126746488458 : Int) * 25269947671577546949142941369822426025000000 ≤ (25895883302361871046462946299615655918875729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9824741509038312014490787849760477198648704 rfl
  have hInt18 : (25895883302361871046462946299615655918875729 : Int) * 1099511627776 < ((1126746488458 : Int)+1) * 25269947671577546949142941369822426025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15445206162539234934652153520061948826351295 rfl
  have hBridge19 : (rdn (q11EdgeS002G015082P01LogArgument / pow2z q11EdgeS002G015082P01LogK)) = N3.frac (1126746488458) 1099511627776 := root129_rdn_cert (1126746488458 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G015082P01LogDown = N3.frac (563373244229) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1126746488458 : Int) * 549755813888 = (563373244229 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G015082P01LogArgument / pow2z q11EdgeS002G015082P01LogK)) = q11EdgeS002G015082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G015082P01LogUp_exact : rup (q11EdgeS002G015082P01LogArgument / pow2z q11EdgeS002G015082P01LogK) = q11EdgeS002G015082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G015082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G015082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G015082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P01LogArgument = N3.frac (25895883302361871046462946299615655918875729) (6317486917894386737285735342455606506250000) := rfl
  have hInt10 : (6317486917894386737285735342455606506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25895883302361871046462946299615655918875729 : Int) * 1 * (25269947671577546949142941369822426025000000 : Int) = (25895883302361871046462946299615655918875729 : Int) * 6317486917894386737285735342455606506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P01LogArgument / pow2z q11EdgeS002G015082P01LogK) = N3.frac (25895883302361871046462946299615655918875729) (25269947671577546949142941369822426025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25269947671577546949142941369822426025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1126746488459 : Int)-1) * 25269947671577546949142941369822426025000000 < (25895883302361871046462946299615655918875729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9824741509038312014490787849760477198648703 rfl
  have hInt18 : (25895883302361871046462946299615655918875729 : Int) * 1099511627776 ≤ (1126746488459 : Int) * 25269947671577546949142941369822426025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15445206162539234934652153520061948826351296 rfl
  have hBridge19 : (rup (q11EdgeS002G015082P01LogArgument / pow2z q11EdgeS002G015082P01LogK)) = N3.frac (1126746488459) 1099511627776 := root129_rup_cert (1126746488459 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G015082P01LogUp = N3.frac (1126746488459) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1126746488459 : Int) * 1099511627776 = (1126746488459 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G015082P01LogArgument / pow2z q11EdgeS002G015082P01LogK)) = q11EdgeS002G015082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G015082P01LogY_exact : logCoordinate q11EdgeS002G015082P01LogDown = q11EdgeS002G015082P01LogY := by
  have hBridge1 : q11EdgeS002G015082P01LogDown = N3.frac (563373244229) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((563373244229 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (13617430341 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G015082P01LogDown - (1 : Rat)) = N3.frac (13617430341) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((563373244229 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1113129058117 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G015082P01LogDown + (1 : Rat)) = N3.frac (1113129058117) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1113129058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1113129058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13617430341 : Int) * 549755813888 * (1113129058117 : Int) = (13617430341 : Int) * 549755813888 * (1113129058117 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G015082P01LogDown - (1 : Rat)) / (q11EdgeS002G015082P01LogDown + (1 : Rat))) = N3.frac (13617430341) (1113129058117) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G015082P01LogDown = ((q11EdgeS002G015082P01LogDown - (1 : Rat)) / (q11EdgeS002G015082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G015082P01LogDown = N3.frac (13617430341) (1113129058117) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G015082P01LogY = N3.frac (13617430341) (1113129058117) := rfl
  have hInt23 : (1113129058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1113129058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13617430341 : Int) * 1113129058117 = (13617430341 : Int) * 1113129058117 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G015082P01LogDown = q11EdgeS002G015082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G015082P01LogH0 : Rat := ((1124443393617008073756991229495126286605739502736639383256939835859475365444720818939149374864767743577894904562189990816428 : Rat) / 1124387297479355509930516100295254069329901328663727461293876588214208598738674465285604917430066219790713860581631256367865)
def q11EdgeS002G015082P01LogH1 : Rat := ((907536059686795336966842448038037546884861421321551828302248216917593249973369291883505233501258369 : Rat) / 2722363699189078937786640756081382312232112109882134721626603166469665149742045575228775224998456355)
def q11EdgeS002G015082P01LogH2 : Rat := ((146490774167781579428076649622772271861197463697941414526227984357017089888 : Rat) / 732375571940081097662668993702447037944938852848548539489228965797978541065)
def q11EdgeS002G015082P01LogH3 : Rat := ((16889831657501752053842482243839014019623213886535 : Rat) / 118215059626529557265481167479423738054355111563517)
def q11EdgeS002G015082P01LogH4 : Rat := ((13631288209950663085829108 : Rat) / 122666573702419516794983211)
def q11EdgeS002G015082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G015082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G015082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G015082P01LogP1 : Rat := ((185434409091987376281 : Rat) / 1239056300024439563585689)
def q11EdgeS002G015082P01LogP2 : Rat := ((34385920075294530520717383253062281390961 : Rat) / 1535260514630253990460794382849658935770845604721)
def q11EdgeS002G015082P01LogP3 : Rat := ((6376332770246547336776200050468570389281678900887633579196041 : Rat) / 1902274212831379474448490892733628669986854163242983219452542768306437769)
def q11EdgeS002G015082P01LogP4 : Rat := ((1182391499424543411515158892633520266739131636276856354522141812923926036932503521 : Rat) / 2357024847782752327088000654615915421845984510720462962447275468804904891551554610587684177487841)
def q11EdgeS002G015082P01LogP5 : Rat := ((219256069011179139378178553558255633644476139956373809172098259868950981509767656494177393385584385401 : Rat) / 2920486486959364960858483377390270309947795658866824574789289839517424931788764844897675110207964207248607430082159107449)
def q11EdgeS002G015082P01LogP6 : Rat := ((40657619596920008625745406665028235462351521553453973150200196617334434423104208794196067778429798797386174389959910073681 : Rat) / 3618647180803244413950146125662328929390195439878918556666507507631617000651849723324330512649864213818626624437498506216051038499913290269697361)
theorem q11EdgeS002G015082P01LogH6_exact : hsum (q11EdgeS002G015082P01LogY ^ 2) 6 0 = q11EdgeS002G015082P01LogH6 := by
  have hBridge1 : q11EdgeS002G015082P01LogY = N3.frac (13617430341) (1113129058117) := rfl
  have hInt2 : (1113129058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1113129058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1239056300024439563585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13617430341 : Int) * (13617430341 : Int) * (1239056300024439563585689 : Int) = (185434409091987376281 : Int) * 1113129058117 * 1113129058117 := rfl
  have hBridge6 : (q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogY) = N3.frac (185434409091987376281) (1239056300024439563585689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P01LogY ^ 2) = (q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogY) := pow_two q11EdgeS002G015082P01LogY
  have hBridge8 : (q11EdgeS002G015082P01LogY ^ 2) = N3.frac (185434409091987376281) (1239056300024439563585689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G015082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G015082P01LogH5_exact : hsum (q11EdgeS002G015082P01LogY ^ 2) 5 1 = q11EdgeS002G015082P01LogH5 := by
  have hBridge1 : q11EdgeS002G015082P01LogY = N3.frac (13617430341) (1113129058117) := rfl
  have hInt2 : (1113129058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1113129058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1239056300024439563585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13617430341 : Int) * (13617430341 : Int) * (1239056300024439563585689 : Int) = (185434409091987376281 : Int) * 1113129058117 * 1113129058117 := rfl
  have hBridge6 : (q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogY) = N3.frac (185434409091987376281) (1239056300024439563585689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P01LogY ^ 2) = (q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogY) := pow_two q11EdgeS002G015082P01LogY
  have hBridge8 : (q11EdgeS002G015082P01LogY ^ 2) = N3.frac (185434409091987376281) (1239056300024439563585689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1239056300024439563585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (185434409091987376281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1239056300024439563585689 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G015082P01LogY ^ 2) * q11EdgeS002G015082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G015082P01LogY ^ 2) * q11EdgeS002G015082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G015082P01LogY ^ 2) * q11EdgeS002G015082P01LogH6)) = q11EdgeS002G015082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P01LogY ^ 2) 5 0 q11EdgeS002G015082P01LogH6 q11EdgeS002G015082P01LogH5 q11EdgeS002G015082P01LogH6_exact hBridge32
theorem q11EdgeS002G015082P01LogH4_exact : hsum (q11EdgeS002G015082P01LogY ^ 2) 4 2 = q11EdgeS002G015082P01LogH4 := by
  have hBridge1 : q11EdgeS002G015082P01LogY = N3.frac (13617430341) (1113129058117) := rfl
  have hInt2 : (1113129058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1113129058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1239056300024439563585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13617430341 : Int) * (13617430341 : Int) * (1239056300024439563585689 : Int) = (185434409091987376281 : Int) * 1113129058117 * 1113129058117 := rfl
  have hBridge6 : (q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogY) = N3.frac (185434409091987376281) (1239056300024439563585689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P01LogY ^ 2) = (q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogY) := pow_two q11EdgeS002G015082P01LogY
  have hBridge8 : (q11EdgeS002G015082P01LogY ^ 2) = N3.frac (185434409091987376281) (1239056300024439563585689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P01LogH4 = N3.frac (13631288209950663085829108) (122666573702419516794983211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1239056300024439563585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13629619300268835199442579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (185434409091987376281 : Int) * (1 : Int) * (13629619300268835199442579 : Int) = (185434409091987376281 : Int) * 1239056300024439563585689 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G015082P01LogY ^ 2) * q11EdgeS002G015082P01LogH5) = N3.frac (185434409091987376281) (13629619300268835199442579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13629619300268835199442579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (122666573702419516794983211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13629619300268835199442579 + (185434409091987376281 : Int) * 9) * (122666573702419516794983211 : Int) = (13631288209950663085829108 : Int) * 9 * 13629619300268835199442579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G015082P01LogY ^ 2) * q11EdgeS002G015082P01LogH5)) = N3.frac (13631288209950663085829108) (122666573702419516794983211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (122666573702419516794983211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (122666573702419516794983211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13631288209950663085829108 : Int) * 122666573702419516794983211 = (13631288209950663085829108 : Int) * 122666573702419516794983211 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G015082P01LogY ^ 2) * q11EdgeS002G015082P01LogH5)) = q11EdgeS002G015082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P01LogY ^ 2) 4 1 q11EdgeS002G015082P01LogH5 q11EdgeS002G015082P01LogH4 q11EdgeS002G015082P01LogH5_exact hBridge32
theorem q11EdgeS002G015082P01LogH3_exact : hsum (q11EdgeS002G015082P01LogY ^ 2) 3 3 = q11EdgeS002G015082P01LogH3 := by
  have hBridge1 : q11EdgeS002G015082P01LogY = N3.frac (13617430341) (1113129058117) := rfl
  have hInt2 : (1113129058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1113129058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1239056300024439563585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13617430341 : Int) * (13617430341 : Int) * (1239056300024439563585689 : Int) = (185434409091987376281 : Int) * 1113129058117 * 1113129058117 := rfl
  have hBridge6 : (q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogY) = N3.frac (185434409091987376281) (1239056300024439563585689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P01LogY ^ 2) = (q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogY) := pow_two q11EdgeS002G015082P01LogY
  have hBridge8 : (q11EdgeS002G015082P01LogY ^ 2) = N3.frac (185434409091987376281) (1239056300024439563585689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P01LogH3 = N3.frac (16889831657501752053842482243839014019623213886535) (118215059626529557265481167479423738054355111563517) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P01LogH4 = N3.frac (13631288209950663085829108) (122666573702419516794983211) := rfl
  have hInt19 : (1239056300024439563585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (122666573702419516794983211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16887865660932793895068738211346248293479301651931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (185434409091987376281 : Int) * (13631288209950663085829108 : Int) * (16887865660932793895068738211346248293479301651931 : Int) = (280856652708308396249147498966532306273176372 : Int) * 1239056300024439563585689 * 122666573702419516794983211 := rfl
  have hBridge23 : ((q11EdgeS002G015082P01LogY ^ 2) * q11EdgeS002G015082P01LogH4) = N3.frac (280856652708308396249147498966532306273176372) (16887865660932793895068738211346248293479301651931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16887865660932793895068738211346248293479301651931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (118215059626529557265481167479423738054355111563517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16887865660932793895068738211346248293479301651931 + (280856652708308396249147498966532306273176372 : Int) * 7) * (118215059626529557265481167479423738054355111563517 : Int) = (16889831657501752053842482243839014019623213886535 : Int) * 7 * 16887865660932793895068738211346248293479301651931 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G015082P01LogY ^ 2) * q11EdgeS002G015082P01LogH4)) = N3.frac (16889831657501752053842482243839014019623213886535) (118215059626529557265481167479423738054355111563517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (118215059626529557265481167479423738054355111563517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (118215059626529557265481167479423738054355111563517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16889831657501752053842482243839014019623213886535 : Int) * 118215059626529557265481167479423738054355111563517 = (16889831657501752053842482243839014019623213886535 : Int) * 118215059626529557265481167479423738054355111563517 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G015082P01LogY ^ 2) * q11EdgeS002G015082P01LogH4)) = q11EdgeS002G015082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P01LogY ^ 2) 3 2 q11EdgeS002G015082P01LogH4 q11EdgeS002G015082P01LogH3 q11EdgeS002G015082P01LogH4_exact hBridge32
theorem q11EdgeS002G015082P01LogH2_exact : hsum (q11EdgeS002G015082P01LogY ^ 2) 2 4 = q11EdgeS002G015082P01LogH2 := by
  have hBridge1 : q11EdgeS002G015082P01LogY = N3.frac (13617430341) (1113129058117) := rfl
  have hInt2 : (1113129058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1113129058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1239056300024439563585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13617430341 : Int) * (13617430341 : Int) * (1239056300024439563585689 : Int) = (185434409091987376281 : Int) * 1113129058117 * 1113129058117 := rfl
  have hBridge6 : (q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogY) = N3.frac (185434409091987376281) (1239056300024439563585689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P01LogY ^ 2) = (q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogY) := pow_two q11EdgeS002G015082P01LogY
  have hBridge8 : (q11EdgeS002G015082P01LogY ^ 2) = N3.frac (185434409091987376281) (1239056300024439563585689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P01LogH2 = N3.frac (146490774167781579428076649622772271861197463697941414526227984357017089888) (732375571940081097662668993702447037944938852848548539489228965797978541065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P01LogH3 = N3.frac (16889831657501752053842482243839014019623213886535) (118215059626529557265481167479423738054355111563517) := rfl
  have hInt19 : (1239056300024439563585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (118215059626529557265481167479423738054355111563517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (146475114388016219532533798740489407588987770569709707897845793159595708213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (185434409091987376281 : Int) * (16889831657501752053842482243839014019623213886535 : Int) * (146475114388016219532533798740489407588987770569709707897845793159595708213 : Int) = (3131955953071979108570176456572854441938625646341325676438239484276335 : Int) * 1239056300024439563585689 * 118215059626529557265481167479423738054355111563517 := rfl
  have hBridge23 : ((q11EdgeS002G015082P01LogY ^ 2) * q11EdgeS002G015082P01LogH3) = N3.frac (3131955953071979108570176456572854441938625646341325676438239484276335) (146475114388016219532533798740489407588987770569709707897845793159595708213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (146475114388016219532533798740489407588987770569709707897845793159595708213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (732375571940081097662668993702447037944938852848548539489228965797978541065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 146475114388016219532533798740489407588987770569709707897845793159595708213 + (3131955953071979108570176456572854441938625646341325676438239484276335 : Int) * 5) * (732375571940081097662668993702447037944938852848548539489228965797978541065 : Int) = (146490774167781579428076649622772271861197463697941414526227984357017089888 : Int) * 5 * 146475114388016219532533798740489407588987770569709707897845793159595708213 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G015082P01LogY ^ 2) * q11EdgeS002G015082P01LogH3)) = N3.frac (146490774167781579428076649622772271861197463697941414526227984357017089888) (732375571940081097662668993702447037944938852848548539489228965797978541065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (732375571940081097662668993702447037944938852848548539489228965797978541065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (732375571940081097662668993702447037944938852848548539489228965797978541065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (146490774167781579428076649622772271861197463697941414526227984357017089888 : Int) * 732375571940081097662668993702447037944938852848548539489228965797978541065 = (146490774167781579428076649622772271861197463697941414526227984357017089888 : Int) * 732375571940081097662668993702447037944938852848548539489228965797978541065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G015082P01LogY ^ 2) * q11EdgeS002G015082P01LogH3)) = q11EdgeS002G015082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P01LogY ^ 2) 2 3 q11EdgeS002G015082P01LogH3 q11EdgeS002G015082P01LogH2 q11EdgeS002G015082P01LogH3_exact hBridge32
theorem q11EdgeS002G015082P01LogH1_exact : hsum (q11EdgeS002G015082P01LogY ^ 2) 1 5 = q11EdgeS002G015082P01LogH1 := by
  have hBridge1 : q11EdgeS002G015082P01LogY = N3.frac (13617430341) (1113129058117) := rfl
  have hInt2 : (1113129058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1113129058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1239056300024439563585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13617430341 : Int) * (13617430341 : Int) * (1239056300024439563585689 : Int) = (185434409091987376281 : Int) * 1113129058117 * 1113129058117 := rfl
  have hBridge6 : (q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogY) = N3.frac (185434409091987376281) (1239056300024439563585689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P01LogY ^ 2) = (q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogY) := pow_two q11EdgeS002G015082P01LogY
  have hBridge8 : (q11EdgeS002G015082P01LogY ^ 2) = N3.frac (185434409091987376281) (1239056300024439563585689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P01LogH1 = N3.frac (907536059686795336966842448038037546884861421321551828302248216917593249973369291883505233501258369) (2722363699189078937786640756081382312232112109882134721626603166469665149742045575228775224998456355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P01LogH2 = N3.frac (146490774167781579428076649622772271861197463697941414526227984357017089888) (732375571940081097662668993702447037944938852848548539489228965797978541065) := rfl
  have hInt19 : (1239056300024439563585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (732375571940081097662668993702447037944938852848548539489228965797978541065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (907454566396359645928880252027127437410704036627378240542201055489888383247348525076258408332818785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (185434409091987376281 : Int) * (146490774167781579428076649622772271861197463697941414526227984357017089888 : Int) * (907454566396359645928880252027127437410704036627378240542201055489888383247348525076258408332818785 : Int) = (27164430145230345987398670303369824719128231391195920015720475901622242006922269082275056146528 : Int) * 1239056300024439563585689 * 732375571940081097662668993702447037944938852848548539489228965797978541065 := rfl
  have hBridge23 : ((q11EdgeS002G015082P01LogY ^ 2) * q11EdgeS002G015082P01LogH2) = N3.frac (27164430145230345987398670303369824719128231391195920015720475901622242006922269082275056146528) (907454566396359645928880252027127437410704036627378240542201055489888383247348525076258408332818785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (907454566396359645928880252027127437410704036627378240542201055489888383247348525076258408332818785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2722363699189078937786640756081382312232112109882134721626603166469665149742045575228775224998456355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 907454566396359645928880252027127437410704036627378240542201055489888383247348525076258408332818785 + (27164430145230345987398670303369824719128231391195920015720475901622242006922269082275056146528 : Int) * 3) * (2722363699189078937786640756081382312232112109882134721626603166469665149742045575228775224998456355 : Int) = (907536059686795336966842448038037546884861421321551828302248216917593249973369291883505233501258369 : Int) * 3 * 907454566396359645928880252027127437410704036627378240542201055489888383247348525076258408332818785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G015082P01LogY ^ 2) * q11EdgeS002G015082P01LogH2)) = N3.frac (907536059686795336966842448038037546884861421321551828302248216917593249973369291883505233501258369) (2722363699189078937786640756081382312232112109882134721626603166469665149742045575228775224998456355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2722363699189078937786640756081382312232112109882134721626603166469665149742045575228775224998456355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2722363699189078937786640756081382312232112109882134721626603166469665149742045575228775224998456355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (907536059686795336966842448038037546884861421321551828302248216917593249973369291883505233501258369 : Int) * 2722363699189078937786640756081382312232112109882134721626603166469665149742045575228775224998456355 = (907536059686795336966842448038037546884861421321551828302248216917593249973369291883505233501258369 : Int) * 2722363699189078937786640756081382312232112109882134721626603166469665149742045575228775224998456355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G015082P01LogY ^ 2) * q11EdgeS002G015082P01LogH2)) = q11EdgeS002G015082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P01LogY ^ 2) 1 4 q11EdgeS002G015082P01LogH2 q11EdgeS002G015082P01LogH1 q11EdgeS002G015082P01LogH2_exact hBridge32
theorem q11EdgeS002G015082P01LogH0_exact : hsum (q11EdgeS002G015082P01LogY ^ 2) 0 6 = q11EdgeS002G015082P01LogH0 := by
  have hBridge1 : q11EdgeS002G015082P01LogY = N3.frac (13617430341) (1113129058117) := rfl
  have hInt2 : (1113129058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1113129058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1239056300024439563585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13617430341 : Int) * (13617430341 : Int) * (1239056300024439563585689 : Int) = (185434409091987376281 : Int) * 1113129058117 * 1113129058117 := rfl
  have hBridge6 : (q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogY) = N3.frac (185434409091987376281) (1239056300024439563585689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P01LogY ^ 2) = (q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogY) := pow_two q11EdgeS002G015082P01LogY
  have hBridge8 : (q11EdgeS002G015082P01LogY ^ 2) = N3.frac (185434409091987376281) (1239056300024439563585689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P01LogH0 = N3.frac (1124443393617008073756991229495126286605739502736639383256939835859475365444720818939149374864767743577894904562189990816428) (1124387297479355509930516100295254069329901328663727461293876588214208598738674465285604917430066219790713860581631256367865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P01LogH1 = N3.frac (907536059686795336966842448038037546884861421321551828302248216917593249973369291883505233501258369) (2722363699189078937786640756081382312232112109882134721626603166469665149742045575228775224998456355) := rfl
  have hInt19 : (1239056300024439563585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2722363699189078937786640756081382312232112109882134721626603166469665149742045575228775224998456355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1124387297479355509930516100295254069329901328663727461293876588214208598738674465285604917430066219790713860581631256367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (185434409091987376281 : Int) * (907536059686795336966842448038037546884861421321551828302248216917593249973369291883505233501258369 : Int) * (1124387297479355509930516100295254069329901328663727461293876588214208598738674465285604917430066219790713860581631256367865 : Int) = (56096137652563826475129199872217275838174072911921963063247645266766706046353653544457434701523787181043980558734448563 : Int) * 1239056300024439563585689 * 2722363699189078937786640756081382312232112109882134721626603166469665149742045575228775224998456355 := rfl
  have hBridge23 : ((q11EdgeS002G015082P01LogY ^ 2) * q11EdgeS002G015082P01LogH1) = N3.frac (56096137652563826475129199872217275838174072911921963063247645266766706046353653544457434701523787181043980558734448563) (1124387297479355509930516100295254069329901328663727461293876588214208598738674465285604917430066219790713860581631256367865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1124387297479355509930516100295254069329901328663727461293876588214208598738674465285604917430066219790713860581631256367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1124387297479355509930516100295254069329901328663727461293876588214208598738674465285604917430066219790713860581631256367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1124387297479355509930516100295254069329901328663727461293876588214208598738674465285604917430066219790713860581631256367865 + (56096137652563826475129199872217275838174072911921963063247645266766706046353653544457434701523787181043980558734448563 : Int) * 1) * (1124387297479355509930516100295254069329901328663727461293876588214208598738674465285604917430066219790713860581631256367865 : Int) = (1124443393617008073756991229495126286605739502736639383256939835859475365444720818939149374864767743577894904562189990816428 : Int) * 1 * 1124387297479355509930516100295254069329901328663727461293876588214208598738674465285604917430066219790713860581631256367865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G015082P01LogY ^ 2) * q11EdgeS002G015082P01LogH1)) = N3.frac (1124443393617008073756991229495126286605739502736639383256939835859475365444720818939149374864767743577894904562189990816428) (1124387297479355509930516100295254069329901328663727461293876588214208598738674465285604917430066219790713860581631256367865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1124387297479355509930516100295254069329901328663727461293876588214208598738674465285604917430066219790713860581631256367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1124387297479355509930516100295254069329901328663727461293876588214208598738674465285604917430066219790713860581631256367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1124443393617008073756991229495126286605739502736639383256939835859475365444720818939149374864767743577894904562189990816428 : Int) * 1124387297479355509930516100295254069329901328663727461293876588214208598738674465285604917430066219790713860581631256367865 = (1124443393617008073756991229495126286605739502736639383256939835859475365444720818939149374864767743577894904562189990816428 : Int) * 1124387297479355509930516100295254069329901328663727461293876588214208598738674465285604917430066219790713860581631256367865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G015082P01LogY ^ 2) * q11EdgeS002G015082P01LogH1)) = q11EdgeS002G015082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P01LogY ^ 2) 0 5 q11EdgeS002G015082P01LogH1 q11EdgeS002G015082P01LogH0 q11EdgeS002G015082P01LogH1_exact hBridge32
theorem q11EdgeS002G015082P01LogP0_exact : (q11EdgeS002G015082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G015082P01LogP0 := by
  have hBridge1 : q11EdgeS002G015082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G015082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G015082P01LogP1_exact : (q11EdgeS002G015082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G015082P01LogP1 := by
  have hBridge1 : q11EdgeS002G015082P01LogP1 = N3.frac (185434409091987376281) (1239056300024439563585689) := rfl
  have hBridge2 : q11EdgeS002G015082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G015082P01LogY = N3.frac (13617430341) (1113129058117) := rfl
  have hInt4 : (1113129058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1113129058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1239056300024439563585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13617430341 : Int) * (13617430341 : Int) * (1239056300024439563585689 : Int) = (185434409091987376281 : Int) * 1113129058117 * 1113129058117 := rfl
  have hBridge8 : (q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogY) = N3.frac (185434409091987376281) (1239056300024439563585689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P01LogY ^ 2) = (q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogY) := pow_two q11EdgeS002G015082P01LogY
  have hBridge10 : (q11EdgeS002G015082P01LogY ^ 2) = N3.frac (185434409091987376281) (1239056300024439563585689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1239056300024439563585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1239056300024439563585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (185434409091987376281 : Int) * (1239056300024439563585689 : Int) = (185434409091987376281 : Int) * 1 * 1239056300024439563585689 := rfl
  have hBridge15 : (q11EdgeS002G015082P01LogP0 * (q11EdgeS002G015082P01LogY ^ 2)) = N3.frac (185434409091987376281) (1239056300024439563585689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1239056300024439563585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1239056300024439563585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (185434409091987376281 : Int) * 1239056300024439563585689 = (185434409091987376281 : Int) * 1239056300024439563585689 := rfl
  have hBridge19 : (q11EdgeS002G015082P01LogP0 * (q11EdgeS002G015082P01LogY ^ 2)) = q11EdgeS002G015082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P01LogY ^ 2) 0 q11EdgeS002G015082P01LogP0 q11EdgeS002G015082P01LogP1 q11EdgeS002G015082P01LogP0_exact hBridge19
theorem q11EdgeS002G015082P01LogP2_exact : (q11EdgeS002G015082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G015082P01LogP2 := by
  have hBridge1 : q11EdgeS002G015082P01LogP2 = N3.frac (34385920075294530520717383253062281390961) (1535260514630253990460794382849658935770845604721) := rfl
  have hBridge2 : q11EdgeS002G015082P01LogP1 = N3.frac (185434409091987376281) (1239056300024439563585689) := rfl
  have hBridge3 : q11EdgeS002G015082P01LogY = N3.frac (13617430341) (1113129058117) := rfl
  have hInt4 : (1113129058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1113129058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1239056300024439563585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13617430341 : Int) * (13617430341 : Int) * (1239056300024439563585689 : Int) = (185434409091987376281 : Int) * 1113129058117 * 1113129058117 := rfl
  have hBridge8 : (q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogY) = N3.frac (185434409091987376281) (1239056300024439563585689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P01LogY ^ 2) = (q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogY) := pow_two q11EdgeS002G015082P01LogY
  have hBridge10 : (q11EdgeS002G015082P01LogY ^ 2) = N3.frac (185434409091987376281) (1239056300024439563585689) := hBridge9.trans hBridge8
  have hInt11 : (1239056300024439563585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1239056300024439563585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1535260514630253990460794382849658935770845604721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (185434409091987376281 : Int) * (185434409091987376281 : Int) * (1535260514630253990460794382849658935770845604721 : Int) = (34385920075294530520717383253062281390961 : Int) * 1239056300024439563585689 * 1239056300024439563585689 := rfl
  have hBridge15 : (q11EdgeS002G015082P01LogP1 * (q11EdgeS002G015082P01LogY ^ 2)) = N3.frac (34385920075294530520717383253062281390961) (1535260514630253990460794382849658935770845604721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1535260514630253990460794382849658935770845604721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1535260514630253990460794382849658935770845604721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34385920075294530520717383253062281390961 : Int) * 1535260514630253990460794382849658935770845604721 = (34385920075294530520717383253062281390961 : Int) * 1535260514630253990460794382849658935770845604721 := rfl
  have hBridge19 : (q11EdgeS002G015082P01LogP1 * (q11EdgeS002G015082P01LogY ^ 2)) = q11EdgeS002G015082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P01LogY ^ 2) 1 q11EdgeS002G015082P01LogP1 q11EdgeS002G015082P01LogP2 q11EdgeS002G015082P01LogP1_exact hBridge19
theorem q11EdgeS002G015082P01LogP3_exact : (q11EdgeS002G015082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G015082P01LogP3 := by
  have hBridge1 : q11EdgeS002G015082P01LogP3 = N3.frac (6376332770246547336776200050468570389281678900887633579196041) (1902274212831379474448490892733628669986854163242983219452542768306437769) := rfl
  have hBridge2 : q11EdgeS002G015082P01LogP2 = N3.frac (34385920075294530520717383253062281390961) (1535260514630253990460794382849658935770845604721) := rfl
  have hBridge3 : q11EdgeS002G015082P01LogY = N3.frac (13617430341) (1113129058117) := rfl
  have hInt4 : (1113129058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1113129058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1239056300024439563585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13617430341 : Int) * (13617430341 : Int) * (1239056300024439563585689 : Int) = (185434409091987376281 : Int) * 1113129058117 * 1113129058117 := rfl
  have hBridge8 : (q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogY) = N3.frac (185434409091987376281) (1239056300024439563585689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P01LogY ^ 2) = (q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogY) := pow_two q11EdgeS002G015082P01LogY
  have hBridge10 : (q11EdgeS002G015082P01LogY ^ 2) = N3.frac (185434409091987376281) (1239056300024439563585689) := hBridge9.trans hBridge8
  have hInt11 : (1535260514630253990460794382849658935770845604721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1239056300024439563585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1902274212831379474448490892733628669986854163242983219452542768306437769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34385920075294530520717383253062281390961 : Int) * (185434409091987376281 : Int) * (1902274212831379474448490892733628669986854163242983219452542768306437769 : Int) = (6376332770246547336776200050468570389281678900887633579196041 : Int) * 1535260514630253990460794382849658935770845604721 * 1239056300024439563585689 := rfl
  have hBridge15 : (q11EdgeS002G015082P01LogP2 * (q11EdgeS002G015082P01LogY ^ 2)) = N3.frac (6376332770246547336776200050468570389281678900887633579196041) (1902274212831379474448490892733628669986854163242983219452542768306437769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1902274212831379474448490892733628669986854163242983219452542768306437769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1902274212831379474448490892733628669986854163242983219452542768306437769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6376332770246547336776200050468570389281678900887633579196041 : Int) * 1902274212831379474448490892733628669986854163242983219452542768306437769 = (6376332770246547336776200050468570389281678900887633579196041 : Int) * 1902274212831379474448490892733628669986854163242983219452542768306437769 := rfl
  have hBridge19 : (q11EdgeS002G015082P01LogP2 * (q11EdgeS002G015082P01LogY ^ 2)) = q11EdgeS002G015082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P01LogY ^ 2) 2 q11EdgeS002G015082P01LogP2 q11EdgeS002G015082P01LogP3 q11EdgeS002G015082P01LogP2_exact hBridge19
theorem q11EdgeS002G015082P01LogP4_exact : (q11EdgeS002G015082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G015082P01LogP4 := by
  have hBridge1 : q11EdgeS002G015082P01LogP4 = N3.frac (1182391499424543411515158892633520266739131636276856354522141812923926036932503521) (2357024847782752327088000654615915421845984510720462962447275468804904891551554610587684177487841) := rfl
  have hBridge2 : q11EdgeS002G015082P01LogP3 = N3.frac (6376332770246547336776200050468570389281678900887633579196041) (1902274212831379474448490892733628669986854163242983219452542768306437769) := rfl
  have hBridge3 : q11EdgeS002G015082P01LogY = N3.frac (13617430341) (1113129058117) := rfl
  have hInt4 : (1113129058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1113129058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1239056300024439563585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13617430341 : Int) * (13617430341 : Int) * (1239056300024439563585689 : Int) = (185434409091987376281 : Int) * 1113129058117 * 1113129058117 := rfl
  have hBridge8 : (q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogY) = N3.frac (185434409091987376281) (1239056300024439563585689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P01LogY ^ 2) = (q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogY) := pow_two q11EdgeS002G015082P01LogY
  have hBridge10 : (q11EdgeS002G015082P01LogY ^ 2) = N3.frac (185434409091987376281) (1239056300024439563585689) := hBridge9.trans hBridge8
  have hInt11 : (1902274212831379474448490892733628669986854163242983219452542768306437769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1239056300024439563585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2357024847782752327088000654615915421845984510720462962447275468804904891551554610587684177487841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6376332770246547336776200050468570389281678900887633579196041 : Int) * (185434409091987376281 : Int) * (2357024847782752327088000654615915421845984510720462962447275468804904891551554610587684177487841 : Int) = (1182391499424543411515158892633520266739131636276856354522141812923926036932503521 : Int) * 1902274212831379474448490892733628669986854163242983219452542768306437769 * 1239056300024439563585689 := rfl
  have hBridge15 : (q11EdgeS002G015082P01LogP3 * (q11EdgeS002G015082P01LogY ^ 2)) = N3.frac (1182391499424543411515158892633520266739131636276856354522141812923926036932503521) (2357024847782752327088000654615915421845984510720462962447275468804904891551554610587684177487841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2357024847782752327088000654615915421845984510720462962447275468804904891551554610587684177487841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2357024847782752327088000654615915421845984510720462962447275468804904891551554610587684177487841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1182391499424543411515158892633520266739131636276856354522141812923926036932503521 : Int) * 2357024847782752327088000654615915421845984510720462962447275468804904891551554610587684177487841 = (1182391499424543411515158892633520266739131636276856354522141812923926036932503521 : Int) * 2357024847782752327088000654615915421845984510720462962447275468804904891551554610587684177487841 := rfl
  have hBridge19 : (q11EdgeS002G015082P01LogP3 * (q11EdgeS002G015082P01LogY ^ 2)) = q11EdgeS002G015082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P01LogY ^ 2) 3 q11EdgeS002G015082P01LogP3 q11EdgeS002G015082P01LogP4 q11EdgeS002G015082P01LogP3_exact hBridge19
theorem q11EdgeS002G015082P01LogP5_exact : (q11EdgeS002G015082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G015082P01LogP5 := by
  have hBridge1 : q11EdgeS002G015082P01LogP5 = N3.frac (219256069011179139378178553558255633644476139956373809172098259868950981509767656494177393385584385401) (2920486486959364960858483377390270309947795658866824574789289839517424931788764844897675110207964207248607430082159107449) := rfl
  have hBridge2 : q11EdgeS002G015082P01LogP4 = N3.frac (1182391499424543411515158892633520266739131636276856354522141812923926036932503521) (2357024847782752327088000654615915421845984510720462962447275468804904891551554610587684177487841) := rfl
  have hBridge3 : q11EdgeS002G015082P01LogY = N3.frac (13617430341) (1113129058117) := rfl
  have hInt4 : (1113129058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1113129058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1239056300024439563585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13617430341 : Int) * (13617430341 : Int) * (1239056300024439563585689 : Int) = (185434409091987376281 : Int) * 1113129058117 * 1113129058117 := rfl
  have hBridge8 : (q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogY) = N3.frac (185434409091987376281) (1239056300024439563585689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P01LogY ^ 2) = (q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogY) := pow_two q11EdgeS002G015082P01LogY
  have hBridge10 : (q11EdgeS002G015082P01LogY ^ 2) = N3.frac (185434409091987376281) (1239056300024439563585689) := hBridge9.trans hBridge8
  have hInt11 : (2357024847782752327088000654615915421845984510720462962447275468804904891551554610587684177487841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1239056300024439563585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2920486486959364960858483377390270309947795658866824574789289839517424931788764844897675110207964207248607430082159107449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1182391499424543411515158892633520266739131636276856354522141812923926036932503521 : Int) * (185434409091987376281 : Int) * (2920486486959364960858483377390270309947795658866824574789289839517424931788764844897675110207964207248607430082159107449 : Int) = (219256069011179139378178553558255633644476139956373809172098259868950981509767656494177393385584385401 : Int) * 2357024847782752327088000654615915421845984510720462962447275468804904891551554610587684177487841 * 1239056300024439563585689 := rfl
  have hBridge15 : (q11EdgeS002G015082P01LogP4 * (q11EdgeS002G015082P01LogY ^ 2)) = N3.frac (219256069011179139378178553558255633644476139956373809172098259868950981509767656494177393385584385401) (2920486486959364960858483377390270309947795658866824574789289839517424931788764844897675110207964207248607430082159107449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2920486486959364960858483377390270309947795658866824574789289839517424931788764844897675110207964207248607430082159107449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2920486486959364960858483377390270309947795658866824574789289839517424931788764844897675110207964207248607430082159107449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (219256069011179139378178553558255633644476139956373809172098259868950981509767656494177393385584385401 : Int) * 2920486486959364960858483377390270309947795658866824574789289839517424931788764844897675110207964207248607430082159107449 = (219256069011179139378178553558255633644476139956373809172098259868950981509767656494177393385584385401 : Int) * 2920486486959364960858483377390270309947795658866824574789289839517424931788764844897675110207964207248607430082159107449 := rfl
  have hBridge19 : (q11EdgeS002G015082P01LogP4 * (q11EdgeS002G015082P01LogY ^ 2)) = q11EdgeS002G015082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P01LogY ^ 2) 4 q11EdgeS002G015082P01LogP4 q11EdgeS002G015082P01LogP5 q11EdgeS002G015082P01LogP4_exact hBridge19
theorem q11EdgeS002G015082P01LogP6_exact : (q11EdgeS002G015082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G015082P01LogP6 := by
  have hBridge1 : q11EdgeS002G015082P01LogP6 = N3.frac (40657619596920008625745406665028235462351521553453973150200196617334434423104208794196067778429798797386174389959910073681) (3618647180803244413950146125662328929390195439878918556666507507631617000651849723324330512649864213818626624437498506216051038499913290269697361) := rfl
  have hBridge2 : q11EdgeS002G015082P01LogP5 = N3.frac (219256069011179139378178553558255633644476139956373809172098259868950981509767656494177393385584385401) (2920486486959364960858483377390270309947795658866824574789289839517424931788764844897675110207964207248607430082159107449) := rfl
  have hBridge3 : q11EdgeS002G015082P01LogY = N3.frac (13617430341) (1113129058117) := rfl
  have hInt4 : (1113129058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1113129058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1239056300024439563585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13617430341 : Int) * (13617430341 : Int) * (1239056300024439563585689 : Int) = (185434409091987376281 : Int) * 1113129058117 * 1113129058117 := rfl
  have hBridge8 : (q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogY) = N3.frac (185434409091987376281) (1239056300024439563585689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P01LogY ^ 2) = (q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogY) := pow_two q11EdgeS002G015082P01LogY
  have hBridge10 : (q11EdgeS002G015082P01LogY ^ 2) = N3.frac (185434409091987376281) (1239056300024439563585689) := hBridge9.trans hBridge8
  have hInt11 : (2920486486959364960858483377390270309947795658866824574789289839517424931788764844897675110207964207248607430082159107449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1239056300024439563585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3618647180803244413950146125662328929390195439878918556666507507631617000651849723324330512649864213818626624437498506216051038499913290269697361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (219256069011179139378178553558255633644476139956373809172098259868950981509767656494177393385584385401 : Int) * (185434409091987376281 : Int) * (3618647180803244413950146125662328929390195439878918556666507507631617000651849723324330512649864213818626624437498506216051038499913290269697361 : Int) = (40657619596920008625745406665028235462351521553453973150200196617334434423104208794196067778429798797386174389959910073681 : Int) * 2920486486959364960858483377390270309947795658866824574789289839517424931788764844897675110207964207248607430082159107449 * 1239056300024439563585689 := rfl
  have hBridge15 : (q11EdgeS002G015082P01LogP5 * (q11EdgeS002G015082P01LogY ^ 2)) = N3.frac (40657619596920008625745406665028235462351521553453973150200196617334434423104208794196067778429798797386174389959910073681) (3618647180803244413950146125662328929390195439878918556666507507631617000651849723324330512649864213818626624437498506216051038499913290269697361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3618647180803244413950146125662328929390195439878918556666507507631617000651849723324330512649864213818626624437498506216051038499913290269697361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3618647180803244413950146125662328929390195439878918556666507507631617000651849723324330512649864213818626624437498506216051038499913290269697361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40657619596920008625745406665028235462351521553453973150200196617334434423104208794196067778429798797386174389959910073681 : Int) * 3618647180803244413950146125662328929390195439878918556666507507631617000651849723324330512649864213818626624437498506216051038499913290269697361 = (40657619596920008625745406665028235462351521553453973150200196617334434423104208794196067778429798797386174389959910073681 : Int) * 3618647180803244413950146125662328929390195439878918556666507507631617000651849723324330512649864213818626624437498506216051038499913290269697361 := rfl
  have hBridge19 : (q11EdgeS002G015082P01LogP5 * (q11EdgeS002G015082P01LogY ^ 2)) = q11EdgeS002G015082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P01LogY ^ 2) 5 q11EdgeS002G015082P01LogP5 q11EdgeS002G015082P01LogP6 q11EdgeS002G015082P01LogP5_exact hBridge19
def q11EdgeS002G015082P01LogPositive : QI := ⟨((1551149795553 : Rat) / 1099511627776), ((1551149795555 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G015082P01LogPositive_exact : logPos q11EdgeS002G015082P01LogArgument q11EdgeS002G015082P01LogK = q11EdgeS002G015082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G015082P01LogArgument q11EdgeS002G015082P01LogK q11EdgeS002G015082P01LogDown q11EdgeS002G015082P01LogUp q11EdgeS002G015082P01LogY q11EdgeS002G015082P01LogH0 q11EdgeS002G015082P01LogP6 q11EdgeS002G015082P01LogPositive
    q11EdgeS002G015082P01LogDown_exact q11EdgeS002G015082P01LogUp_exact q11EdgeS002G015082P01LogY_exact q11EdgeS002G015082P01LogH0_exact q11EdgeS002G015082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P01LogDown = N3.frac (563373244229) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G015082P01LogUp = N3.frac (1126746488459) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G015082P01LogY = N3.frac (13617430341) (1113129058117) := rfl
  have hBridge7 : q11EdgeS002G015082P01LogH0 = N3.frac (1124443393617008073756991229495126286605739502736639383256939835859475365444720818939149374864767743577894904562189990816428) (1124387297479355509930516100295254069329901328663727461293876588214208598738674465285604917430066219790713860581631256367865) := rfl
  have hBridge8 : q11EdgeS002G015082P01LogP6 = N3.frac (40657619596920008625745406665028235462351521553453973150200196617334434423104208794196067778429798797386174389959910073681) (3618647180803244413950146125662328929390195439878918556666507507631617000651849723324330512649864213818626624437498506216051038499913290269697361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (563373244229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 563373244228 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G015082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1113129058117 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1113129058116 rfl
  have hInt15 : (0 : Int) * 1113129058117 ≤ (13617430341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13617430341 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G015082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1113129058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1124387297479355509930516100295254069329901328663727461293876588214208598738674465285604917430066219790713860581631256367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1251588173401914087021149626837360067798404483320001803212440420778519480550543101764444015137513167452576024492288054192168925916210205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13617430341 : Int) * (1124443393617008073756991229495126286605739502736639383256939835859475365444720818939149374864767743577894904562189990816428 : Int) * (1251588173401914087021149626837360067798404483320001803212440420778519480550543101764444015137513167452576024492288054192168925916210205 : Int) = (15312029584977251477220418229397826806851659009308165669938579919644379653749004238096340130014671043315733970294465302350138008441948 : Int) * 1113129058117 * 1124387297479355509930516100295254069329901328663727461293876588214208598738674465285604917430066219790713860581631256367865 := rfl
  have hBridge21 : (q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogH0) = N3.frac (15312029584977251477220418229397826806851659009308165669938579919644379653749004238096340130014671043315733970294465302350138008441948) (1251588173401914087021149626837360067798404483320001803212440420778519480550543101764444015137513167452576024492288054192168925916210205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1251588173401914087021149626837360067798404483320001803212440420778519480550543101764444015137513167452576024492288054192168925916210205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1251588173401914087021149626837360067798404483320001803212440420778519480550543101764444015137513167452576024492288054192168925916210205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (15312029584977251477220418229397826806851659009308165669938579919644379653749004238096340130014671043315733970294465302350138008441948 : Int) * (1251588173401914087021149626837360067798404483320001803212440420778519480550543101764444015137513167452576024492288054192168925916210205 : Int) = (30624059169954502954440836458795653613703318018616331339877159839288759307498008476192680260029342086631467940588930604700276016883896 : Int) * 1 * 1251588173401914087021149626837360067798404483320001803212440420778519480550543101764444015137513167452576024492288054192168925916210205 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogH0)) = N3.frac (30624059169954502954440836458795653613703318018616331339877159839288759307498008476192680260029342086631467940588930604700276016883896) (1251588173401914087021149626837360067798404483320001803212440420778519480550543101764444015137513167452576024492288054192168925916210205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1113129058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3618647180803244413950146125662328929390195439878918556666507507631617000651849723324330512649864213818626624437498506216051038499913290269697361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4028021328025252857998067812253024923960749249166969113506742593249891021345278057557839069655547106135872550330611807159867362192608185384078644356570529237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13617430341 : Int) * (40657619596920008625745406665028235462351521553453973150200196617334434423104208794196067778429798797386174389959910073681 : Int) * (4028021328025252857998067812253024923960749249166969113506742593249891021345278057557839069655547106135872550330611807159867362192608185384078644356570529237 : Int) = (553652302691934715610207214461739117206717772809519587322535507641055493857254084238884558068882407482051802631757245210975194955221 : Int) * 1113129058117 * 3618647180803244413950146125662328929390195439878918556666507507631617000651849723324330512649864213818626624437498506216051038499913290269697361 := rfl
  have hBridge31 : (q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogP6) = N3.frac (553652302691934715610207214461739117206717772809519587322535507641055493857254084238884558068882407482051802631757245210975194955221) (4028021328025252857998067812253024923960749249166969113506742593249891021345278057557839069655547106135872550330611807159867362192608185384078644356570529237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1113129058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1113129058117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1239056300024439563585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (13617430341 : Int) * (13617430341 : Int) * (1239056300024439563585689 : Int) = (185434409091987376281 : Int) * 1113129058117 * 1113129058117 := rfl
  have hBridge36 : (q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogY) = N3.frac (185434409091987376281) (1239056300024439563585689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G015082P01LogY ^ 2) = (q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogY) := pow_two q11EdgeS002G015082P01LogY
  have hBridge38 : (q11EdgeS002G015082P01LogY ^ 2) = N3.frac (185434409091987376281) (1239056300024439563585689) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1239056300024439563585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1239056300024439563585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1239056300024439563585689 - (185434409091987376281 : Int) * 1) * (1239056300024439563585689 : Int) = (1238870865615347576209408 : Int) * 1 * 1239056300024439563585689 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G015082P01LogY ^ 2)) = N3.frac (1238870865615347576209408) (1239056300024439563585689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4028021328025252857998067812253024923960749249166969113506742593249891021345278057557839069655547106135872550330611807159867362192608185384078644356570529237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1239056300024439563585689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4027418503315223497555337649139981792863550578925273917671116028094357313939207084578295672246452231864227097462242068891361866113571682564972894003830718464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1238870865615347576209408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (553652302691934715610207214461739117206717772809519587322535507641055493857254084238884558068882407482051802631757245210975194955221 : Int) * 1239056300024439563585689 * (4027418503315223497555337649139981792863550578925273917671116028094357313939207084578295672246452231864227097462242068891361866113571682564972894003830718464 : Int) = (553652302691934715610207214461739117206717772809519587322535507641055493857254084238884558068882407482051802631757245210975194955221 : Int) * 4028021328025252857998067812253024923960749249166969113506742593249891021345278057557839069655547106135872550330611807159867362192608185384078644356570529237 * (1238870865615347576209408 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogP6) / ((1 : Rat) - (q11EdgeS002G015082P01LogY ^ 2))) = N3.frac (553652302691934715610207214461739117206717772809519587322535507641055493857254084238884558068882407482051802631757245210975194955221) (4027418503315223497555337649139981792863550578925273917671116028094357313939207084578295672246452231864227097462242068891361866113571682564972894003830718464) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4027418503315223497555337649139981792863550578925273917671116028094357313939207084578295672246452231864227097462242068891361866113571682564972894003830718464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2013709251657611748777668824569990896431775289462636958835558014047178656969603542289147836123226115932113548731121034445680933056785841282486447001915359232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (553652302691934715610207214461739117206717772809519587322535507641055493857254084238884558068882407482051802631757245210975194955221 : Int) * (2013709251657611748777668824569990896431775289462636958835558014047178656969603542289147836123226115932113548731121034445680933056785841282486447001915359232 : Int) = (553652302691934715610207214461739117206717772809519587322535507641055493857254084238884558068882407482051802631757245210975194955221 : Int) * 1 * 4027418503315223497555337649139981792863550578925273917671116028094357313939207084578295672246452231864227097462242068891361866113571682564972894003830718464 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogP6) / ((1 : Rat) - (q11EdgeS002G015082P01LogY ^ 2)))) = N3.frac (553652302691934715610207214461739117206717772809519587322535507641055493857254084238884558068882407482051802631757245210975194955221) (2013709251657611748777668824569990896431775289462636958835558014047178656969603542289147836123226115932113548731121034445680933056785841282486447001915359232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G015082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G015082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G015082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G015082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1126746488459 : Int) * 549755813888 - (563373244229 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G015082P01LogUp - q11EdgeS002G015082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1126746488458 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (563373244229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1126746488458 : Int) = (1 : Int) * 1099511627776 * (563373244229 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G015082P01LogUp - q11EdgeS002G015082P01LogDown) / q11EdgeS002G015082P01LogDown) = N3.frac (1) (1126746488458) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1251588173401914087021149626837360067798404483320001803212440420778519480550543101764444015137513167452576024492288054192168925916210205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2013709251657611748777668824569990896431775289462636958835558014047178656969603542289147836123226115932113548731121034445680933056785841282486447001915359232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (775278061888180523279402497459446495126233486443115229151689835408163782933297363781321916907442054633863716261481598261587159226862548893757282095737413304320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((30624059169954502954440836458795653613703318018616331339877159839288759307498008476192680260029342086631467940588930604700276016883896 : Int) * 2013709251657611748777668824569990896431775289462636958835558014047178656969603542289147836123226115932113548731121034445680933056785841282486447001915359232 - (553652302691934715610207214461739117206717772809519587322535507641055493857254084238884558068882407482051802631757245210975194955221 : Int) * 1251588173401914087021149626837360067798404483320001803212440420778519480550543101764444015137513167452576024492288054192168925916210205) * (775278061888180523279402497459446495126233486443115229151689835408163782933297363781321916907442054633863716261481598261587159226862548893757282095737413304320 : Int) = (18969627346268578834868873374360237582966930799614811164445521807403257028033252142939696368698934168267914906221572149228337866712528111300371713139801686699 : Int) * 1251588173401914087021149626837360067798404483320001803212440420778519480550543101764444015137513167452576024492288054192168925916210205 * 2013709251657611748777668824569990896431775289462636958835558014047178656969603542289147836123226115932113548731121034445680933056785841282486447001915359232 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogP6) / ((1 : Rat) - (q11EdgeS002G015082P01LogY ^ 2))))) = N3.frac (18969627346268578834868873374360237582966930799614811164445521807403257028033252142939696368698934168267914906221572149228337866712528111300371713139801686699) (775278061888180523279402497459446495126233486443115229151689835408163782933297363781321916907442054633863716261481598261587159226862548893757282095737413304320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G015082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (775278061888180523279402497459446495126233486443115229151689835408163782933297363781321916907442054633863716261481598261587159226862548893757282095737413304320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (73936277569597294166507959123558663857100819248496554293793662586990717213945137384540740671867566550623294473789367509993282244383101357818344316076032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((18969627346268578834868873374360237582966930799614811164445521807403257028033252142939696368698934168267914906221572149228337866712528111300371713139801686699 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 775278061888180523279402497459446495126233486443115229151689835408163782933297363781321916907442054633863716261481598261587159226862548893757282095737413304320) * (73936277569597294166507959123558663857100819248496554293793662586990717213945137384540740671867566550623294473789367509993282244383101357818344316076032000000000000000000000 : Int) = (104306529316121179334195317888067364546189932760703267884053648816730943097763422737183702048404685622219797118384158283189967859860063790849640271022604232507329926885733563 : Int) * 775278061888180523279402497459446495126233486443115229151689835408163782933297363781321916907442054633863716261481598261587159226862548893757282095737413304320 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogP6) / ((1 : Rat) - (q11EdgeS002G015082P01LogY ^ 2))))) + ((q11EdgeS002G015082P01LogK : Rat) * L2.lo)) = N3.frac (104306529316121179334195317888067364546189932760703267884053648816730943097763422737183702048404685622219797118384158283189967859860063790849640271022604232507329926885733563) (73936277569597294166507959123558663857100819248496554293793662586990717213945137384540740671867566550623294473789367509993282244383101357818344316076032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1251588173401914087021149626837360067798404483320001803212440420778519480550543101764444015137513167452576024492288054192168925916210205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2013709251657611748777668824569990896431775289462636958835558014047178656969603542289147836123226115932113548731121034445680933056785841282486447001915359232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (775278061888180523279402497459446495126233486443115229151689835408163782933297363781321916907442054633863716261481598261587159226862548893757282095737413304320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((30624059169954502954440836458795653613703318018616331339877159839288759307498008476192680260029342086631467940588930604700276016883896 : Int) * 2013709251657611748777668824569990896431775289462636958835558014047178656969603542289147836123226115932113548731121034445680933056785841282486447001915359232 + (553652302691934715610207214461739117206717772809519587322535507641055493857254084238884558068882407482051802631757245210975194955221 : Int) * 1251588173401914087021149626837360067798404483320001803212440420778519480550543101764444015137513167452576024492288054192168925916210205) * (775278061888180523279402497459446495126233486443115229151689835408163782933297363781321916907442054633863716261481598261587159226862548893757282095737413304320 : Int) = (18969627346268578834869299686633310372697950659169946703565770980088320358115490495280579981429204253912778847331285188682099046600554564379184164039917206869 : Int) * 1251588173401914087021149626837360067798404483320001803212440420778519480550543101764444015137513167452576024492288054192168925916210205 * 2013709251657611748777668824569990896431775289462636958835558014047178656969603542289147836123226115932113548731121034445680933056785841282486447001915359232 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogP6) / ((1 : Rat) - (q11EdgeS002G015082P01LogY ^ 2))))) = N3.frac (18969627346268578834869299686633310372697950659169946703565770980088320358115490495280579981429204253912778847331285188682099046600554564379184164039917206869) (775278061888180523279402497459446495126233486443115229151689835408163782933297363781321916907442054633863716261481598261587159226862548893757282095737413304320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (775278061888180523279402497459446495126233486443115229151689835408163782933297363781321916907442054633863716261481598261587159226862548893757282095737413304320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1126746488458 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (775278061888180523279402497459446495126233486443115229151689835408163782933297363781321916907442054633863716261481598261587159226862548893757282095737413304320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((18969627346268578834869299686633310372697950659169946703565770980088320358115490495280579981429204253912778847331285188682099046600554564379184164039917206869 : Int) * 1126746488458 + (1 : Int) * 775278061888180523279402497459446495126233486443115229151689835408163782933297363781321916907442054633863716261481598261587159226862548893757282095737413304320) * (775278061888180523279402497459446495126233486443115229151689835408163782933297363781321916907442054633863716261481598261587159226862548893757282095737413304320 : Int) = (18969627346956646709790464239280674943269351030647769420601186691763003154607294658898306790660140182314512990944492952669052287812310242602233081382183533909 : Int) * 775278061888180523279402497459446495126233486443115229151689835408163782933297363781321916907442054633863716261481598261587159226862548893757282095737413304320 * 1126746488458 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogP6) / ((1 : Rat) - (q11EdgeS002G015082P01LogY ^ 2))))) + ((q11EdgeS002G015082P01LogUp - q11EdgeS002G015082P01LogDown) / q11EdgeS002G015082P01LogDown)) = N3.frac (18969627346956646709790464239280674943269351030647769420601186691763003154607294658898306790660140182314512990944492952669052287812310242602233081382183533909) (775278061888180523279402497459446495126233486443115229151689835408163782933297363781321916907442054633863716261481598261587159226862548893757282095737413304320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G015082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (775278061888180523279402497459446495126233486443115229151689835408163782933297363781321916907442054633863716261481598261587159226862548893757282095737413304320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (73936277569597294166507959123558663857100819248496554293793662586990717213945137384540740671867566550623294473789367509993282244383101357818344316076032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((18969627346956646709790464239280674943269351030647769420601186691763003154607294658898306790660140182314512990944492952669052287812310242602233081382183533909 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 775278061888180523279402497459446495126233486443115229151689835408163782933297363781321916907442054633863716261481598261587159226862548893757282095737413304320) * (73936277569597294166507959123558663857100819248496554293793662586990717213945137384540740671867566550623294473789367509993282244383101357818344316076032000000000000000000000 : Int) = (104306529316186798600368885372798733412811067063410162877493145034195960090797539690725928647890826897779150176106040618157432483656788618408637967584046316342694703896791877 : Int) * 775278061888180523279402497459446495126233486443115229151689835408163782933297363781321916907442054633863716261481598261587159226862548893757282095737413304320 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogP6) / ((1 : Rat) - (q11EdgeS002G015082P01LogY ^ 2))))) + ((q11EdgeS002G015082P01LogUp - q11EdgeS002G015082P01LogDown) / q11EdgeS002G015082P01LogDown)) + ((q11EdgeS002G015082P01LogK : Rat) * L2.hi)) = N3.frac (104306529316186798600368885372798733412811067063410162877493145034195960090797539690725928647890826897779150176106040618157432483656788618408637967584046316342694703896791877) (73936277569597294166507959123558663857100819248496554293793662586990717213945137384540740671867566550623294473789367509993282244383101357818344316076032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (73936277569597294166507959123558663857100819248496554293793662586990717213945137384540740671867566550623294473789367509993282244383101357818344316076032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1551149795553 : Int) * 73936277569597294166507959123558663857100819248496554293793662586990717213945137384540740671867566550623294473789367509993282244383101357818344316076032000000000000000000000 ≤ (104306529316121179334195317888067364546189932760703267884053648816730943097763422737183702048404685622219797118384158283189967859860063790849640271022604232507329926885733563 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2759393289085535771416051179898323970602262275406625218379464529655224125194645212653718781487876349347918530574701649589136464283704461808735771275805761611976205966245888 rfl
  have hInt114 : (104306529316121179334195317888067364546189932760703267884053648816730943097763422737183702048404685622219797118384158283189967859860063790849640271022604232507329926885733563 : Int) * 1099511627776 < ((1551149795553 : Int)+1) * 73936277569597294166507959123558663857100819248496554293793662586990717213945137384540740671867566550623294473789367509993282244383101357818344316076032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71176884280511758395091907943660339886498556973089929075414198057335493088750492171887021890379690201275375943214665860404145780099396896009608544800226238388023794033754111 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogP6) / ((1 : Rat) - (q11EdgeS002G015082P01LogY ^ 2))))) + ((q11EdgeS002G015082P01LogK : Rat) * L2.lo))) = N3.frac (1551149795553) 1099511627776 := root129_rdn_cert (1551149795553 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (73936277569597294166507959123558663857100819248496554293793662586990717213945137384540740671867566550623294473789367509993282244383101357818344316076032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1551149795555 : Int)-1) * 73936277569597294166507959123558663857100819248496554293793662586990717213945137384540740671867566550623294473789367509993282244383101357818344316076032000000000000000000000 < (104306529316186798600368885372798733412811067063410162877493145034195960090797539690725928647890826897779150176106040618157432483656788618408637967584046316342694703896791877 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 972261883454041686881500683631270366270280282275397958941516289107291603221245380565377152985555195994356471602046650028234706847065125296095050971156927775966984564375551 rfl
  have hInt118 : (104306529316186798600368885372798733412811067063410162877493145034195960090797539690725928647890826897779150176106040618157432483656788618408637967584046316342694703896791877 : Int) * 1099511627776 ≤ (1551149795555 : Int) * 73936277569597294166507959123558663857100819248496554293793662586990717213945137384540740671867566550623294473789367509993282244383101357818344316076032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72964015686143252479626458439927393490830538966221156334852146297883425610723892003975363518882011354628938002187320859965047537536036232522249265104875072224033015435624448 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogP6) / ((1 : Rat) - (q11EdgeS002G015082P01LogY ^ 2))))) + ((q11EdgeS002G015082P01LogUp - q11EdgeS002G015082P01LogDown) / q11EdgeS002G015082P01LogDown)) + ((q11EdgeS002G015082P01LogK : Rat) * L2.hi))) = N3.frac (1551149795555) 1099511627776 := root129_rup_cert (1551149795555 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G015082P01LogPositive.lo = N3.frac (1551149795553) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G015082P01LogPositive.hi = N3.frac (1551149795555) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1551149795553 : Int) * 1099511627776 = (1551149795553 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogP6) / ((1 : Rat) - (q11EdgeS002G015082P01LogY ^ 2))))) + ((q11EdgeS002G015082P01LogK : Rat) * L2.lo))) = q11EdgeS002G015082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1551149795555 : Int) * 1099511627776 = (1551149795555 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G015082P01LogY * q11EdgeS002G015082P01LogP6) / ((1 : Rat) - (q11EdgeS002G015082P01LogY ^ 2))))) + ((q11EdgeS002G015082P01LogUp - q11EdgeS002G015082P01LogDown) / q11EdgeS002G015082P01LogDown)) + ((q11EdgeS002G015082P01LogK : Rat) * L2.hi))) = q11EdgeS002G015082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G015082P01LogValue : QI := ⟨((1551149795553 : Rat) / 1099511627776), ((1551149795555 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G015082P01LogValue_exact : logI q11EdgeS002G015082P01LogArgument = q11EdgeS002G015082P01LogValue := by
  refine q11LogI082_exact q11EdgeS002G015082P01LogArgument q11EdgeS002G015082P01LogK q11EdgeS002G015082P01LogPositive q11EdgeS002G015082P01LogValue q11EdgeS002G015082P01LogK_exact q11EdgeS002G015082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P01LogArgument = N3.frac (25895883302361871046462946299615655918875729) (6317486917894386737285735342455606506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6317486917894386737285735342455606506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6317486917894386737285735342455606506249999 rfl
  have hInt7 : (0 : Int) * 6317486917894386737285735342455606506250000 < (25895883302361871046462946299615655918875729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25895883302361871046462946299615655918875728 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G015082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G015082P01LogPositive.lo = N3.frac (1551149795553) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G015082P01LogPositive.hi = N3.frac (1551149795555) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G015082P01LogValue.lo = N3.frac (1551149795553) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G015082P01LogValue.hi = N3.frac (1551149795555) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1551149795553 : Int) * 1099511627776 = (1551149795553 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G015082P01LogPositive.lo = q11EdgeS002G015082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1551149795555 : Int) * 1099511627776 = (1551149795555 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G015082P01LogPositive.hi = q11EdgeS002G015082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G015082P01AtanMagnitude : Rat := ((5071430207641703937527 : Rat) / 420093979225000000000)
def q11EdgeS002G015082P01AtanReduced : Rat := ((420093979225000000000 : Rat) / 5071430207641703937527)
def q11EdgeS002G015082P01AtanRatio : Rat := ((420093979225000000000 : Rat) / 5071430207641703937527)
def q11EdgeS002G015082P01AtanDown : Rat := ((45539245933 : Rat) / 549755813888)
def q11EdgeS002G015082P01AtanUp : Rat := ((91078491867 : Rat) / 1099511627776)
def q11EdgeS002G015082P01AtanIndex : Nat := 0
theorem q11EdgeS002G015082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G015082P01AtanArgument = q11EdgeS002G015082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G015082P01AtanArgument = N3.frac (5071430207641703937527) (420093979225000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (420093979225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 420093979224999999999 rfl
  have hInt5 : (0 : Int) * 420093979225000000000 ≤ (5071430207641703937527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5071430207641703937527 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G015082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G015082P01AtanMagnitude = N3.frac (5071430207641703937527) (420093979225000000000) := rfl
  have hInt8 : (420093979225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (420093979225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5071430207641703937527 : Int) * 420093979225000000000 = (5071430207641703937527 : Int) * 420093979225000000000 := rfl
  have hBridge11 : q11EdgeS002G015082P01AtanArgument = q11EdgeS002G015082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G015082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G015082P01AtanMagnitude = q11EdgeS002G015082P01AtanReduced := by
  have hBridge1 : q11EdgeS002G015082P01AtanMagnitude = N3.frac (5071430207641703937527) (420093979225000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (420093979225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 420093979224999999999 rfl
  have hInt5 : (1 : Int) * 420093979225000000000 < (5071430207641703937527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4651336228416703937526 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G015082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (420093979225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5071430207641703937527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5071430207641703937527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 420093979225000000000 * (5071430207641703937527 : Int) = (420093979225000000000 : Int) * 1 * (5071430207641703937527 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G015082P01AtanMagnitude) = N3.frac (420093979225000000000) (5071430207641703937527) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G015082P01AtanReduced = N3.frac (420093979225000000000) (5071430207641703937527) := rfl
  have hInt14 : (5071430207641703937527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5071430207641703937527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (420093979225000000000 : Int) * 5071430207641703937527 = (420093979225000000000 : Int) * 5071430207641703937527 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G015082P01AtanMagnitude) = q11EdgeS002G015082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G015082P01AtanIndex_exact : atIdx q11EdgeS002G015082P01AtanReduced = q11EdgeS002G015082P01AtanIndex := by
  have hBridge1 : q11EdgeS002G015082P01AtanReduced = N3.frac (420093979225000000000) (5071430207641703937527) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5071430207641703937527 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5071430207641703937526 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (420093979225000000000 : Int) * 8 < (1 : Int) * 5071430207641703937527 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1710678373841703937526 rfl
  have hBridge13 : q11EdgeS002G015082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G015082P01AtanIndex]
theorem q11EdgeS002G015082P01AtanRatio_exact : (q11EdgeS002G015082P01AtanReduced - (q11EdgeS002G015082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G015082P01AtanReduced * ((q11EdgeS002G015082P01AtanIndex : Rat) / 4)) = q11EdgeS002G015082P01AtanRatio := by
  have hBridge1 : q11EdgeS002G015082P01AtanReduced = N3.frac (420093979225000000000) (5071430207641703937527) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G015082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G015082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G015082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G015082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5071430207641703937527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5071430207641703937527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((420093979225000000000 : Int) * 1 - (0 : Int) * 5071430207641703937527) * (5071430207641703937527 : Int) = (420093979225000000000 : Int) * 5071430207641703937527 * 1 := rfl
  have hBridge16 : (q11EdgeS002G015082P01AtanReduced - ((q11EdgeS002G015082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (420093979225000000000) (5071430207641703937527) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5071430207641703937527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (420093979225000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5071430207641703937527 * 1 := rfl
  have hBridge22 : (q11EdgeS002G015082P01AtanReduced * ((q11EdgeS002G015082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G015082P01AtanReduced * ((q11EdgeS002G015082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5071430207641703937527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5071430207641703937527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (420093979225000000000 : Int) * 1 * (5071430207641703937527 : Int) = (420093979225000000000 : Int) * 5071430207641703937527 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G015082P01AtanReduced - ((q11EdgeS002G015082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G015082P01AtanReduced * ((q11EdgeS002G015082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (420093979225000000000) (5071430207641703937527) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G015082P01AtanRatio = N3.frac (420093979225000000000) (5071430207641703937527) := rfl
  have hInt35 : (5071430207641703937527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5071430207641703937527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (420093979225000000000 : Int) * 5071430207641703937527 = (420093979225000000000 : Int) * 5071430207641703937527 := rfl
  have hBridge38 : ((q11EdgeS002G015082P01AtanReduced - ((q11EdgeS002G015082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G015082P01AtanReduced * ((q11EdgeS002G015082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G015082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G015082P01AtanDown_exact : rdn q11EdgeS002G015082P01AtanRatio = q11EdgeS002G015082P01AtanDown := by
  have hBridge1 : q11EdgeS002G015082P01AtanRatio = N3.frac (420093979225000000000) (5071430207641703937527) := rfl
  have hInt2 : 0 < (5071430207641703937527 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (91078491866 : Int) * 5071430207641703937527 ≤ (420093979225000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 895253837166958344618 rfl
  have hInt4 : (420093979225000000000 : Int) * 1099511627776 < ((91078491866 : Int)+1) * 5071430207641703937527 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4176176370474745592908 rfl
  have hBridge5 : (rdn q11EdgeS002G015082P01AtanRatio) = N3.frac (91078491866) 1099511627776 := root129_rdn_cert (91078491866 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G015082P01AtanDown = N3.frac (45539245933) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (91078491866 : Int) * 549755813888 = (45539245933 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G015082P01AtanRatio) = q11EdgeS002G015082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G015082P01AtanUp_exact : rup q11EdgeS002G015082P01AtanRatio = q11EdgeS002G015082P01AtanUp := by
  have hBridge1 : q11EdgeS002G015082P01AtanRatio = N3.frac (420093979225000000000) (5071430207641703937527) := rfl
  have hInt2 : 0 < (5071430207641703937527 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((91078491867 : Int)-1) * 5071430207641703937527 < (420093979225000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 895253837166958344617 rfl
  have hInt4 : (420093979225000000000 : Int) * 1099511627776 ≤ (91078491867 : Int) * 5071430207641703937527 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4176176370474745592909 rfl
  have hBridge5 : (rup q11EdgeS002G015082P01AtanRatio) = N3.frac (91078491867) 1099511627776 := root129_rup_cert (91078491867 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G015082P01AtanUp = N3.frac (91078491867) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (91078491867 : Int) * 1099511627776 = (91078491867 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G015082P01AtanRatio) = q11EdgeS002G015082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G015082P01AtanH0 : Rat := ((8717885398231230557124804832950927044968226744703544740700841303392353433429661514696406538837471892044935782567296702317 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G015082P01AtanH1 : Rat := ((9597490551317396196025394641307470804368545374905971549584660568647944562999547858639682487141787 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G015082P01AtanH2 : Rat := ((19038370161861671441388894048421318305899778290779137045988937633797179037 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G015082P01AtanH3 : Rat := ((8995050689785358329009738126664112192603385803055 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G015082P01AtanH4 : Rat := ((3305881597658913917077583 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G015082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G015082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G015082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G015082P01AtanP1 : Rat := ((2073822920146257040489 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G015082P01AtanP2 : Rat := ((4300741504123948805576303537652600985359121 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G015082P01AtanP3 : Rat := ((8918976304876533278212141226192783536537739959185150256302450169 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G015082P01AtanP4 : Rat := ((18496377485294325561041833832972927877521286621381041969250991341113649661797337892641 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G015082P01AtanP5 : Rat := ((38358211568680560725196934257313952703842528559132874539657342144316775527066215185679459536396408672141449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G015082P01AtanP6 : Rat := ((79548138326949059492851364750843203969195245721674858271179080747443697954712462129218166709587353876364069130526662632728128561 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G015082P01AtanH6_exact : hsum (-q11EdgeS002G015082P01AtanDown ^ 2) 6 0 = q11EdgeS002G015082P01AtanH6 := by
  have hBridge1 : q11EdgeS002G015082P01AtanDown = N3.frac (45539245933) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45539245933 : Int) * (45539245933 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2073822920146257040489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G015082P01AtanDown * q11EdgeS002G015082P01AtanDown) = N3.frac (2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P01AtanDown ^ 2) = (q11EdgeS002G015082P01AtanDown * q11EdgeS002G015082P01AtanDown) := pow_two q11EdgeS002G015082P01AtanDown
  have hBridge8 : (q11EdgeS002G015082P01AtanDown ^ 2) = N3.frac (2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P01AtanDown ^ 2)) = N3.frac (-2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G015082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G015082P01AtanH5_exact : hsum (-q11EdgeS002G015082P01AtanDown ^ 2) 5 1 = q11EdgeS002G015082P01AtanH5 := by
  have hBridge1 : q11EdgeS002G015082P01AtanDown = N3.frac (45539245933) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45539245933 : Int) * (45539245933 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2073822920146257040489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G015082P01AtanDown * q11EdgeS002G015082P01AtanDown) = N3.frac (2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P01AtanDown ^ 2) = (q11EdgeS002G015082P01AtanDown * q11EdgeS002G015082P01AtanDown) := pow_two q11EdgeS002G015082P01AtanDown
  have hBridge8 : (q11EdgeS002G015082P01AtanDown ^ 2) = N3.frac (2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P01AtanDown ^ 2)) = N3.frac (-2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2073822920146257040489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P01AtanDown ^ 2)) * q11EdgeS002G015082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G015082P01AtanDown ^ 2)) * q11EdgeS002G015082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G015082P01AtanDown ^ 2)) * q11EdgeS002G015082P01AtanH6)) = q11EdgeS002G015082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P01AtanDown ^ 2) 5 0 q11EdgeS002G015082P01AtanH6 q11EdgeS002G015082P01AtanH5 q11EdgeS002G015082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_78ec9f31e5423168 : q11EdgeS002G015082P01AtanH4 = N3.frac (3305881597658913917077583) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G015082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P01AtanH4_exact : hsum (-q11EdgeS002G015082P01AtanDown ^ 2) 4 2 = q11EdgeS002G015082P01AtanH4 := by
  have hBridge1 : q11EdgeS002G015082P01AtanDown = N3.frac (45539245933) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45539245933 : Int) * (45539245933 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2073822920146257040489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G015082P01AtanDown * q11EdgeS002G015082P01AtanDown) = N3.frac (2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P01AtanDown ^ 2) = (q11EdgeS002G015082P01AtanDown * q11EdgeS002G015082P01AtanDown) := pow_two q11EdgeS002G015082P01AtanDown
  have hBridge8 : (q11EdgeS002G015082P01AtanDown ^ 2) = N3.frac (2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P01AtanDown ^ 2)) = N3.frac (-2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P01AtanH4 = N3.frac (3305881597658913917077583) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_78ec9f31e5423168
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2073822920146257040489 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2073822920146257040489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P01AtanDown ^ 2)) * q11EdgeS002G015082P01AtanH5) = N3.frac (-2073822920146257040489) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2073822920146257040489 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3305881597658913917077583 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G015082P01AtanDown ^ 2)) * q11EdgeS002G015082P01AtanH5)) = N3.frac (3305881597658913917077583) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3305881597658913917077583 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3305881597658913917077583 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G015082P01AtanDown ^ 2)) * q11EdgeS002G015082P01AtanH5)) = q11EdgeS002G015082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P01AtanDown ^ 2) 4 1 q11EdgeS002G015082P01AtanH5 q11EdgeS002G015082P01AtanH4 q11EdgeS002G015082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c6eea0888155071e : q11EdgeS002G015082P01AtanH3 = N3.frac (8995050689785358329009738126664112192603385803055) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G015082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P01AtanH3_exact : hsum (-q11EdgeS002G015082P01AtanDown ^ 2) 3 3 = q11EdgeS002G015082P01AtanH3 := by
  have hBridge1 : q11EdgeS002G015082P01AtanDown = N3.frac (45539245933) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45539245933 : Int) * (45539245933 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2073822920146257040489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G015082P01AtanDown * q11EdgeS002G015082P01AtanDown) = N3.frac (2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P01AtanDown ^ 2) = (q11EdgeS002G015082P01AtanDown * q11EdgeS002G015082P01AtanDown) := pow_two q11EdgeS002G015082P01AtanDown
  have hBridge8 : (q11EdgeS002G015082P01AtanDown ^ 2) = N3.frac (2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P01AtanDown ^ 2)) = N3.frac (-2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P01AtanH3 = N3.frac (8995050689785358329009738126664112192603385803055) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c6eea0888155071e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P01AtanH4 = N3.frac (3305881597658913917077583) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_78ec9f31e5423168
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2073822920146257040489 : Int) * (3305881597658913917077583 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-6855813028514782482223110823984141645385258087 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P01AtanDown ^ 2)) * q11EdgeS002G015082P01AtanH4) = N3.frac (-6855813028514782482223110823984141645385258087) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-6855813028514782482223110823984141645385258087 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8995050689785358329009738126664112192603385803055 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G015082P01AtanDown ^ 2)) * q11EdgeS002G015082P01AtanH4)) = N3.frac (8995050689785358329009738126664112192603385803055) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8995050689785358329009738126664112192603385803055 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8995050689785358329009738126664112192603385803055 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G015082P01AtanDown ^ 2)) * q11EdgeS002G015082P01AtanH4)) = q11EdgeS002G015082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P01AtanDown ^ 2) 3 2 q11EdgeS002G015082P01AtanH4 q11EdgeS002G015082P01AtanH3 q11EdgeS002G015082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e28d58d7242ec6f2 : q11EdgeS002G015082P01AtanH2 = N3.frac (19038370161861671441388894048421318305899778290779137045988937633797179037) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G015082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P01AtanH2_exact : hsum (-q11EdgeS002G015082P01AtanDown ^ 2) 2 4 = q11EdgeS002G015082P01AtanH2 := by
  have hBridge1 : q11EdgeS002G015082P01AtanDown = N3.frac (45539245933) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45539245933 : Int) * (45539245933 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2073822920146257040489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G015082P01AtanDown * q11EdgeS002G015082P01AtanDown) = N3.frac (2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P01AtanDown ^ 2) = (q11EdgeS002G015082P01AtanDown * q11EdgeS002G015082P01AtanDown) := pow_two q11EdgeS002G015082P01AtanDown
  have hBridge8 : (q11EdgeS002G015082P01AtanDown ^ 2) = N3.frac (2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P01AtanDown ^ 2)) = N3.frac (-2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P01AtanH2 = N3.frac (19038370161861671441388894048421318305899778290779137045988937633797179037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e28d58d7242ec6f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P01AtanH3 = N3.frac (8995050689785358329009738126664112192603385803055) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c6eea0888155071e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2073822920146257040489 : Int) * (8995050689785358329009738126664112192603385803055 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-18654142288354275476049840362119249658939156015434896984315902914893895 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P01AtanDown ^ 2)) * q11EdgeS002G015082P01AtanH3) = N3.frac (-18654142288354275476049840362119249658939156015434896984315902914893895) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-18654142288354275476049840362119249658939156015434896984315902914893895 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19038370161861671441388894048421318305899778290779137045988937633797179037 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G015082P01AtanDown ^ 2)) * q11EdgeS002G015082P01AtanH3)) = N3.frac (19038370161861671441388894048421318305899778290779137045988937633797179037) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19038370161861671441388894048421318305899778290779137045988937633797179037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19038370161861671441388894048421318305899778290779137045988937633797179037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G015082P01AtanDown ^ 2)) * q11EdgeS002G015082P01AtanH3)) = q11EdgeS002G015082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P01AtanDown ^ 2) 2 3 q11EdgeS002G015082P01AtanH3 q11EdgeS002G015082P01AtanH2 q11EdgeS002G015082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9a915195d8e45c70 : q11EdgeS002G015082P01AtanH1 = N3.frac (9597490551317396196025394641307470804368545374905971549584660568647944562999547858639682487141787) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G015082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P01AtanH1_exact : hsum (-q11EdgeS002G015082P01AtanDown ^ 2) 1 5 = q11EdgeS002G015082P01AtanH1 := by
  have hBridge1 : q11EdgeS002G015082P01AtanDown = N3.frac (45539245933) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45539245933 : Int) * (45539245933 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2073822920146257040489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G015082P01AtanDown * q11EdgeS002G015082P01AtanDown) = N3.frac (2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P01AtanDown ^ 2) = (q11EdgeS002G015082P01AtanDown * q11EdgeS002G015082P01AtanDown) := pow_two q11EdgeS002G015082P01AtanDown
  have hBridge8 : (q11EdgeS002G015082P01AtanDown ^ 2) = N3.frac (2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P01AtanDown ^ 2)) = N3.frac (-2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P01AtanH1 = N3.frac (9597490551317396196025394641307470804368545374905971549584660568647944562999547858639682487141787) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9a915195d8e45c70
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P01AtanH2 = N3.frac (19038370161861671441388894048421318305899778290779137045988937633797179037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e28d58d7242ec6f2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2073822920146257040489 : Int) * (19038370161861671441388894048421318305899778290779137045988937633797179037 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-39482208403897339780269697074688150186625419320332939824843560393710840424826497909228491029093 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P01AtanDown ^ 2)) * q11EdgeS002G015082P01AtanH2) = N3.frac (-39482208403897339780269697074688150186625419320332939824843560393710840424826497909228491029093) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-39482208403897339780269697074688150186625419320332939824843560393710840424826497909228491029093 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9597490551317396196025394641307470804368545374905971549584660568647944562999547858639682487141787 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G015082P01AtanDown ^ 2)) * q11EdgeS002G015082P01AtanH2)) = N3.frac (9597490551317396196025394641307470804368545374905971549584660568647944562999547858639682487141787) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9597490551317396196025394641307470804368545374905971549584660568647944562999547858639682487141787 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9597490551317396196025394641307470804368545374905971549584660568647944562999547858639682487141787 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G015082P01AtanDown ^ 2)) * q11EdgeS002G015082P01AtanH2)) = q11EdgeS002G015082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P01AtanDown ^ 2) 1 4 q11EdgeS002G015082P01AtanH2 q11EdgeS002G015082P01AtanH1 q11EdgeS002G015082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8f69fc0b1842a8b5 : q11EdgeS002G015082P01AtanH0 = N3.frac (8717885398231230557124804832950927044968226744703544740700841303392353433429661514696406538837471892044935782567296702317) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G015082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P01AtanH0_exact : hsum (-q11EdgeS002G015082P01AtanDown ^ 2) 0 6 = q11EdgeS002G015082P01AtanH0 := by
  have hBridge1 : q11EdgeS002G015082P01AtanDown = N3.frac (45539245933) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45539245933 : Int) * (45539245933 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2073822920146257040489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G015082P01AtanDown * q11EdgeS002G015082P01AtanDown) = N3.frac (2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P01AtanDown ^ 2) = (q11EdgeS002G015082P01AtanDown * q11EdgeS002G015082P01AtanDown) := pow_two q11EdgeS002G015082P01AtanDown
  have hBridge8 : (q11EdgeS002G015082P01AtanDown ^ 2) = N3.frac (2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P01AtanDown ^ 2)) = N3.frac (-2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P01AtanH0 = N3.frac (8717885398231230557124804832950927044968226744703544740700841303392353433429661514696406538837471892044935782567296702317) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8f69fc0b1842a8b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P01AtanH1 = N3.frac (9597490551317396196025394641307470804368545374905971549584660568647944562999547858639682487141787) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9a915195d8e45c70
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2073822920146257040489 : Int) * (9597490551317396196025394641307470804368545374905971549584660568647944562999547858639682487141787 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-19903495881209152990195099656920752446256235914872712383372241933177826617559910490821145845807000460342040563142813843 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P01AtanDown ^ 2)) * q11EdgeS002G015082P01AtanH1) = N3.frac (-19903495881209152990195099656920752446256235914872712383372241933177826617559910490821145845807000460342040563142813843) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-19903495881209152990195099656920752446256235914872712383372241933177826617559910490821145845807000460342040563142813843 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8717885398231230557124804832950927044968226744703544740700841303392353433429661514696406538837471892044935782567296702317 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G015082P01AtanDown ^ 2)) * q11EdgeS002G015082P01AtanH1)) = N3.frac (8717885398231230557124804832950927044968226744703544740700841303392353433429661514696406538837471892044935782567296702317) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8717885398231230557124804832950927044968226744703544740700841303392353433429661514696406538837471892044935782567296702317 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8717885398231230557124804832950927044968226744703544740700841303392353433429661514696406538837471892044935782567296702317 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G015082P01AtanDown ^ 2)) * q11EdgeS002G015082P01AtanH1)) = q11EdgeS002G015082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P01AtanDown ^ 2) 0 5 q11EdgeS002G015082P01AtanH1 q11EdgeS002G015082P01AtanH0 q11EdgeS002G015082P01AtanH1_exact hBridge33
theorem q11EdgeS002G015082P01AtanP0_exact : (q11EdgeS002G015082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G015082P01AtanP0 := by
  have hBridge1 : q11EdgeS002G015082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G015082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8f1ddb18e4446cb6 : q11EdgeS002G015082P01AtanP1 = N3.frac (2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G015082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P01AtanP1_exact : (q11EdgeS002G015082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G015082P01AtanP1 := by
  have hBridge1 : q11EdgeS002G015082P01AtanP1 = N3.frac (2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8f1ddb18e4446cb6
  have hBridge2 : q11EdgeS002G015082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G015082P01AtanDown = N3.frac (45539245933) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45539245933 : Int) * (45539245933 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2073822920146257040489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G015082P01AtanDown * q11EdgeS002G015082P01AtanDown) = N3.frac (2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P01AtanDown ^ 2) = (q11EdgeS002G015082P01AtanDown * q11EdgeS002G015082P01AtanDown) := pow_two q11EdgeS002G015082P01AtanDown
  have hBridge10 : (q11EdgeS002G015082P01AtanDown ^ 2) = N3.frac (2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2073822920146257040489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2073822920146257040489 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P01AtanP0 * (q11EdgeS002G015082P01AtanDown ^ 2)) = N3.frac (2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2073822920146257040489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2073822920146257040489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P01AtanP0 * (q11EdgeS002G015082P01AtanDown ^ 2)) = q11EdgeS002G015082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P01AtanDown ^ 2) 0 q11EdgeS002G015082P01AtanP0 q11EdgeS002G015082P01AtanP1 q11EdgeS002G015082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e4fdae56cb63fa16 : q11EdgeS002G015082P01AtanP2 = N3.frac (4300741504123948805576303537652600985359121) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G015082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P01AtanP2_exact : (q11EdgeS002G015082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G015082P01AtanP2 := by
  have hBridge1 : q11EdgeS002G015082P01AtanP2 = N3.frac (4300741504123948805576303537652600985359121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e4fdae56cb63fa16
  have hBridge2 : q11EdgeS002G015082P01AtanP1 = N3.frac (2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8f1ddb18e4446cb6
  have hBridge3 : q11EdgeS002G015082P01AtanDown = N3.frac (45539245933) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45539245933 : Int) * (45539245933 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2073822920146257040489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G015082P01AtanDown * q11EdgeS002G015082P01AtanDown) = N3.frac (2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P01AtanDown ^ 2) = (q11EdgeS002G015082P01AtanDown * q11EdgeS002G015082P01AtanDown) := pow_two q11EdgeS002G015082P01AtanDown
  have hBridge10 : (q11EdgeS002G015082P01AtanDown ^ 2) = N3.frac (2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2073822920146257040489 : Int) * (2073822920146257040489 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (4300741504123948805576303537652600985359121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P01AtanP1 * (q11EdgeS002G015082P01AtanDown ^ 2)) = N3.frac (4300741504123948805576303537652600985359121) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4300741504123948805576303537652600985359121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (4300741504123948805576303537652600985359121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P01AtanP1 * (q11EdgeS002G015082P01AtanDown ^ 2)) = q11EdgeS002G015082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P01AtanDown ^ 2) 1 q11EdgeS002G015082P01AtanP1 q11EdgeS002G015082P01AtanP2 q11EdgeS002G015082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ad81891970df35b4 : q11EdgeS002G015082P01AtanP3 = N3.frac (8918976304876533278212141226192783536537739959185150256302450169) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G015082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P01AtanP3_exact : (q11EdgeS002G015082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G015082P01AtanP3 := by
  have hBridge1 : q11EdgeS002G015082P01AtanP3 = N3.frac (8918976304876533278212141226192783536537739959185150256302450169) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ad81891970df35b4
  have hBridge2 : q11EdgeS002G015082P01AtanP2 = N3.frac (4300741504123948805576303537652600985359121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e4fdae56cb63fa16
  have hBridge3 : q11EdgeS002G015082P01AtanDown = N3.frac (45539245933) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45539245933 : Int) * (45539245933 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2073822920146257040489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G015082P01AtanDown * q11EdgeS002G015082P01AtanDown) = N3.frac (2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P01AtanDown ^ 2) = (q11EdgeS002G015082P01AtanDown * q11EdgeS002G015082P01AtanDown) := pow_two q11EdgeS002G015082P01AtanDown
  have hBridge10 : (q11EdgeS002G015082P01AtanDown ^ 2) = N3.frac (2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4300741504123948805576303537652600985359121 : Int) * (2073822920146257040489 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (8918976304876533278212141226192783536537739959185150256302450169 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P01AtanP2 * (q11EdgeS002G015082P01AtanDown ^ 2)) = N3.frac (8918976304876533278212141226192783536537739959185150256302450169) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8918976304876533278212141226192783536537739959185150256302450169 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (8918976304876533278212141226192783536537739959185150256302450169 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P01AtanP2 * (q11EdgeS002G015082P01AtanDown ^ 2)) = q11EdgeS002G015082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P01AtanDown ^ 2) 2 q11EdgeS002G015082P01AtanP2 q11EdgeS002G015082P01AtanP3 q11EdgeS002G015082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b8bcafbc18591a2f : q11EdgeS002G015082P01AtanP4 = N3.frac (18496377485294325561041833832972927877521286621381041969250991341113649661797337892641) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G015082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P01AtanP4_exact : (q11EdgeS002G015082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G015082P01AtanP4 := by
  have hBridge1 : q11EdgeS002G015082P01AtanP4 = N3.frac (18496377485294325561041833832972927877521286621381041969250991341113649661797337892641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b8bcafbc18591a2f
  have hBridge2 : q11EdgeS002G015082P01AtanP3 = N3.frac (8918976304876533278212141226192783536537739959185150256302450169) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ad81891970df35b4
  have hBridge3 : q11EdgeS002G015082P01AtanDown = N3.frac (45539245933) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45539245933 : Int) * (45539245933 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2073822920146257040489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G015082P01AtanDown * q11EdgeS002G015082P01AtanDown) = N3.frac (2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P01AtanDown ^ 2) = (q11EdgeS002G015082P01AtanDown * q11EdgeS002G015082P01AtanDown) := pow_two q11EdgeS002G015082P01AtanDown
  have hBridge10 : (q11EdgeS002G015082P01AtanDown ^ 2) = N3.frac (2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8918976304876533278212141226192783536537739959185150256302450169 : Int) * (2073822920146257040489 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (18496377485294325561041833832972927877521286621381041969250991341113649661797337892641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P01AtanP3 * (q11EdgeS002G015082P01AtanDown ^ 2)) = N3.frac (18496377485294325561041833832972927877521286621381041969250991341113649661797337892641) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18496377485294325561041833832972927877521286621381041969250991341113649661797337892641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (18496377485294325561041833832972927877521286621381041969250991341113649661797337892641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P01AtanP3 * (q11EdgeS002G015082P01AtanDown ^ 2)) = q11EdgeS002G015082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P01AtanDown ^ 2) 3 q11EdgeS002G015082P01AtanP3 q11EdgeS002G015082P01AtanP4 q11EdgeS002G015082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_97ef1e027393e87a : q11EdgeS002G015082P01AtanP5 = N3.frac (38358211568680560725196934257313952703842528559132874539657342144316775527066215185679459536396408672141449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G015082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P01AtanP5_exact : (q11EdgeS002G015082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G015082P01AtanP5 := by
  have hBridge1 : q11EdgeS002G015082P01AtanP5 = N3.frac (38358211568680560725196934257313952703842528559132874539657342144316775527066215185679459536396408672141449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_97ef1e027393e87a
  have hBridge2 : q11EdgeS002G015082P01AtanP4 = N3.frac (18496377485294325561041833832972927877521286621381041969250991341113649661797337892641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b8bcafbc18591a2f
  have hBridge3 : q11EdgeS002G015082P01AtanDown = N3.frac (45539245933) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45539245933 : Int) * (45539245933 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2073822920146257040489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G015082P01AtanDown * q11EdgeS002G015082P01AtanDown) = N3.frac (2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P01AtanDown ^ 2) = (q11EdgeS002G015082P01AtanDown * q11EdgeS002G015082P01AtanDown) := pow_two q11EdgeS002G015082P01AtanDown
  have hBridge10 : (q11EdgeS002G015082P01AtanDown ^ 2) = N3.frac (2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18496377485294325561041833832972927877521286621381041969250991341113649661797337892641 : Int) * (2073822920146257040489 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (38358211568680560725196934257313952703842528559132874539657342144316775527066215185679459536396408672141449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P01AtanP4 * (q11EdgeS002G015082P01AtanDown ^ 2)) = N3.frac (38358211568680560725196934257313952703842528559132874539657342144316775527066215185679459536396408672141449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38358211568680560725196934257313952703842528559132874539657342144316775527066215185679459536396408672141449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (38358211568680560725196934257313952703842528559132874539657342144316775527066215185679459536396408672141449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P01AtanP4 * (q11EdgeS002G015082P01AtanDown ^ 2)) = q11EdgeS002G015082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P01AtanDown ^ 2) 4 q11EdgeS002G015082P01AtanP4 q11EdgeS002G015082P01AtanP5 q11EdgeS002G015082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5afdca8c77541cba : q11EdgeS002G015082P01AtanP6 = N3.frac (79548138326949059492851364750843203969195245721674858271179080747443697954712462129218166709587353876364069130526662632728128561) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G015082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P01AtanP6_exact : (q11EdgeS002G015082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G015082P01AtanP6 := by
  have hBridge1 : q11EdgeS002G015082P01AtanP6 = N3.frac (79548138326949059492851364750843203969195245721674858271179080747443697954712462129218166709587353876364069130526662632728128561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5afdca8c77541cba
  have hBridge2 : q11EdgeS002G015082P01AtanP5 = N3.frac (38358211568680560725196934257313952703842528559132874539657342144316775527066215185679459536396408672141449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_97ef1e027393e87a
  have hBridge3 : q11EdgeS002G015082P01AtanDown = N3.frac (45539245933) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45539245933 : Int) * (45539245933 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2073822920146257040489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G015082P01AtanDown * q11EdgeS002G015082P01AtanDown) = N3.frac (2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P01AtanDown ^ 2) = (q11EdgeS002G015082P01AtanDown * q11EdgeS002G015082P01AtanDown) := pow_two q11EdgeS002G015082P01AtanDown
  have hBridge10 : (q11EdgeS002G015082P01AtanDown ^ 2) = N3.frac (2073822920146257040489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38358211568680560725196934257313952703842528559132874539657342144316775527066215185679459536396408672141449 : Int) * (2073822920146257040489 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (79548138326949059492851364750843203969195245721674858271179080747443697954712462129218166709587353876364069130526662632728128561 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P01AtanP5 * (q11EdgeS002G015082P01AtanDown ^ 2)) = N3.frac (79548138326949059492851364750843203969195245721674858271179080747443697954712462129218166709587353876364069130526662632728128561) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (79548138326949059492851364750843203969195245721674858271179080747443697954712462129218166709587353876364069130526662632728128561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (79548138326949059492851364750843203969195245721674858271179080747443697954712462129218166709587353876364069130526662632728128561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P01AtanP5 * (q11EdgeS002G015082P01AtanDown ^ 2)) = q11EdgeS002G015082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P01AtanDown ^ 2) 5 q11EdgeS002G015082P01AtanP5 q11EdgeS002G015082P01AtanP6 q11EdgeS002G015082P01AtanP5_exact hBridge19
def q11EdgeS002G015082P01AtanSeries : QI := ⟨((1559839826644873528651182653162070606931040470403234078773105519806598337223910780626290541681172559566162236441473983319079719164784395285093515216135010747 : Rat) / (45045 * 2 ^ 507)), ((1559839826662064058233175739816195565617641182355544286144497553839456178834094112919551360418930342605809158581305222047021707717278896070031970398310614597 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G015082P01AtanShifted : QI := ⟨((1559839826644873528651182653162070606931040470403234078773105519806598337223910780626290541681172559566162236441473983319079719164784395285093515216135010747 : Rat) / (45045 * 2 ^ 507)), ((1559839826662064058233175739816195565617641182355544286144497553839456178834094112919551360418930342605809158581305222047021707717278896070031970398310614597 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G015082P01AtanPositive : QI := ⟨((535711623874041977160114748074560441193619400395914491805112148748426318712660293625249180844057568880026572774809775138818200837539256783505646853147821691640104241507471 : Rat) / (859165191650390625 * 2 ^ 507)), ((535711623874369860492870046876193155530564685336332996478322582026506765867911591432672403209008680956737573960751018586953833745251642048093983371009867450254754919306097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G015082P01AtanValue : QI := ⟨((1636237798741 : Rat) / 1099511627776), ((1636237798743 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f1d5e49eaa9f741d : q11EdgeS002G015082P01AtanSeries.lo = N3.frac (1559839826644873528651182653162070606931040470403234078773105519806598337223910780626290541681172559566162236441473983319079719164784395285093515216135010747) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G015082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_748c3c5a38a4cc06 : q11EdgeS002G015082P01AtanSeries.hi = N3.frac (1559839826662064058233175739816195565617641182355544286144497553839456178834094112919551360418930342605809158581305222047021707717278896070031970398310614597) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G015082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P01AtanSeries_exact : atser q11EdgeS002G015082P01AtanRatio = q11EdgeS002G015082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G015082P01AtanRatio q11EdgeS002G015082P01AtanDown q11EdgeS002G015082P01AtanUp q11EdgeS002G015082P01AtanH0 q11EdgeS002G015082P01AtanP6 q11EdgeS002G015082P01AtanSeries
    q11EdgeS002G015082P01AtanDown_exact q11EdgeS002G015082P01AtanUp_exact q11EdgeS002G015082P01AtanH0_exact q11EdgeS002G015082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P01AtanDown = N3.frac (45539245933) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G015082P01AtanUp = N3.frac (91078491867) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G015082P01AtanH0 = N3.frac (8717885398231230557124804832950927044968226744703544740700841303392353433429661514696406538837471892044935782567296702317) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8f69fc0b1842a8b5
  have hBridge7 : q11EdgeS002G015082P01AtanP6 = N3.frac (79548138326949059492851364750843203969195245721674858271179080747443697954712462129218166709587353876364069130526662632728128561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5afdca8c77541cba
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (45539245933 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45539245933 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G015082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (45539245933 : Int) * (8717885398231230557124804832950927044968226744703544740700841303392353433429661514696406538837471892044935782567296702317 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (397005927165761651542131092662379248821149027897962729123644326895188650196610299374704951203468948407809156889523938649793753926761 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G015082P01AtanDown * q11EdgeS002G015082P01AtanH0) = N3.frac (397005927165761651542131092662379248821149027897962729123644326895188650196610299374704951203468948407809156889523938649793753926761) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (45539245933 : Int) * (79548138326949059492851364750843203969195245721674858271179080747443697954712462129218166709587353876364069130526662632728128561 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (3622562234783236381808006554803335934674864051013717439474143364042704022230619909202414918799291897122444219979667167445527501266220392413 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G015082P01AtanDown * q11EdgeS002G015082P01AtanP6) = N3.frac (3622562234783236381808006554803335934674864051013717439474143364042704022230619909202414918799291897122444219979667167445527501266220392413) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3622562234783236381808006554803335934674864051013717439474143364042704022230619909202414918799291897122444219979667167445527501266220392413 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (3622562234783236381808006554803335934674864051013717439474143364042704022230619909202414918799291897122444219979667167445527501266220392413 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G015082P01AtanDown * q11EdgeS002G015082P01AtanP6) / (13 : Rat)) = N3.frac (3622562234783236381808006554803335934674864051013717439474143364042704022230619909202414918799291897122444219979667167445527501266220392413) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((397005927165761651542131092662379248821149027897962729123644326895188650196610299374704951203468948407809156889523938649793753926761 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (3622562234783236381808006554803335934674864051013717439474143364042704022230619909202414918799291897122444219979667167445527501266220392413 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1559839826644873528651182653162070606931040470403234078773105519806598337223910780626290541681172559566162236441473983319079719164784395285093515216135010747 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G015082P01AtanDown * q11EdgeS002G015082P01AtanH0) - ((q11EdgeS002G015082P01AtanDown * q11EdgeS002G015082P01AtanP6) / (13 : Rat))) = N3.frac (1559839826644873528651182653162070606931040470403234078773105519806598337223910780626290541681172559566162236441473983319079719164784395285093515216135010747) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((397005927165761651542131092662379248821149027897962729123644326895188650196610299374704951203468948407809156889523938649793753926761 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (3622562234783236381808006554803335934674864051013717439474143364042704022230619909202414918799291897122444219979667167445527501266220392413 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1559839826644898633007469700990196536416465257521261375580979044868453893037423596565164599877143332301549515534321041857524178258254792790677290123454432837 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G015082P01AtanDown * q11EdgeS002G015082P01AtanH0) + ((q11EdgeS002G015082P01AtanDown * q11EdgeS002G015082P01AtanP6) / (13 : Rat))) = N3.frac (1559839826644898633007469700990196536416465257521261375580979044868453893037423596565164599877143332301549515534321041857524178258254792790677290123454432837) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((91078491867 : Int) * 549755813888 - (45539245933 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G015082P01AtanUp - q11EdgeS002G015082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1559839826644898633007469700990196536416465257521261375580979044868453893037423596565164599877143332301549515534321041857524178258254792790677290123454432837 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1559839826662064058233175739816195565617641182355544286144497553839456178834094112919551360418930342605809158581305222047021707717278896070031970398310614597 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G015082P01AtanDown * q11EdgeS002G015082P01AtanH0) + ((q11EdgeS002G015082P01AtanDown * q11EdgeS002G015082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G015082P01AtanUp - q11EdgeS002G015082P01AtanDown)) = N3.frac (1559839826662064058233175739816195565617641182355544286144497553839456178834094112919551360418930342605809158581305222047021707717278896070031970398310614597) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G015082P01AtanSeries.lo = N3.frac (1559839826644873528651182653162070606931040470403234078773105519806598337223910780626290541681172559566162236441473983319079719164784395285093515216135010747) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f1d5e49eaa9f741d
  have hBridge52 : q11EdgeS002G015082P01AtanSeries.hi = N3.frac (1559839826662064058233175739816195565617641182355544286144497553839456178834094112919551360418930342605809158581305222047021707717278896070031970398310614597) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_748c3c5a38a4cc06
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1559839826644873528651182653162070606931040470403234078773105519806598337223910780626290541681172559566162236441473983319079719164784395285093515216135010747 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1559839826644873528651182653162070606931040470403234078773105519806598337223910780626290541681172559566162236441473983319079719164784395285093515216135010747 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G015082P01AtanDown * q11EdgeS002G015082P01AtanH0) - ((q11EdgeS002G015082P01AtanDown * q11EdgeS002G015082P01AtanP6) / (13 : Rat))) = q11EdgeS002G015082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1559839826662064058233175739816195565617641182355544286144497553839456178834094112919551360418930342605809158581305222047021707717278896070031970398310614597 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1559839826662064058233175739816195565617641182355544286144497553839456178834094112919551360418930342605809158581305222047021707717278896070031970398310614597 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G015082P01AtanDown * q11EdgeS002G015082P01AtanH0) + ((q11EdgeS002G015082P01AtanDown * q11EdgeS002G015082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G015082P01AtanUp - q11EdgeS002G015082P01AtanDown)) = q11EdgeS002G015082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f012bba9b2a311ca : q11EdgeS002G015082P01AtanShifted.lo = N3.frac (1559839826644873528651182653162070606931040470403234078773105519806598337223910780626290541681172559566162236441473983319079719164784395285093515216135010747) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G015082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_00674b81bf110467 : q11EdgeS002G015082P01AtanShifted.hi = N3.frac (1559839826662064058233175739816195565617641182355544286144497553839456178834094112919551360418930342605809158581305222047021707717278896070031970398310614597) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G015082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P01AtanShifted_exact : atanS q11EdgeS002G015082P01AtanReduced = q11EdgeS002G015082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G015082P01AtanReduced q11EdgeS002G015082P01AtanRatio q11EdgeS002G015082P01AtanIndex q11EdgeS002G015082P01AtanSeries q11EdgeS002G015082P01AtanShifted
    q11EdgeS002G015082P01AtanIndex_exact q11EdgeS002G015082P01AtanRatio_exact q11EdgeS002G015082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P01AtanSeries.lo = N3.frac (1559839826644873528651182653162070606931040470403234078773105519806598337223910780626290541681172559566162236441473983319079719164784395285093515216135010747) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f1d5e49eaa9f741d
  have hBridge5 : q11EdgeS002G015082P01AtanSeries.hi = N3.frac (1559839826662064058233175739816195565617641182355544286144497553839456178834094112919551360418930342605809158581305222047021707717278896070031970398310614597) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_748c3c5a38a4cc06
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1559839826644873528651182653162070606931040470403234078773105519806598337223910780626290541681172559566162236441473983319079719164784395285093515216135010747 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1559839826644873528651182653162070606931040470403234078773105519806598337223910780626290541681172559566162236441473983319079719164784395285093515216135010747 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G015082P01AtanSeries.lo) = N3.frac (1559839826644873528651182653162070606931040470403234078773105519806598337223910780626290541681172559566162236441473983319079719164784395285093515216135010747) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1559839826662064058233175739816195565617641182355544286144497553839456178834094112919551360418930342605809158581305222047021707717278896070031970398310614597 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1559839826662064058233175739816195565617641182355544286144497553839456178834094112919551360418930342605809158581305222047021707717278896070031970398310614597 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G015082P01AtanSeries.hi) = N3.frac (1559839826662064058233175739816195565617641182355544286144497553839456178834094112919551360418930342605809158581305222047021707717278896070031970398310614597) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G015082P01AtanShifted.lo = N3.frac (1559839826644873528651182653162070606931040470403234078773105519806598337223910780626290541681172559566162236441473983319079719164784395285093515216135010747) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f012bba9b2a311ca
  have hBridge17 : q11EdgeS002G015082P01AtanShifted.hi = N3.frac (1559839826662064058233175739816195565617641182355544286144497553839456178834094112919551360418930342605809158581305222047021707717278896070031970398310614597) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_00674b81bf110467
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1559839826644873528651182653162070606931040470403234078773105519806598337223910780626290541681172559566162236441473983319079719164784395285093515216135010747 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1559839826644873528651182653162070606931040470403234078773105519806598337223910780626290541681172559566162236441473983319079719164784395285093515216135010747 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G015082P01AtanSeries.lo) = q11EdgeS002G015082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1559839826662064058233175739816195565617641182355544286144497553839456178834094112919551360418930342605809158581305222047021707717278896070031970398310614597 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1559839826662064058233175739816195565617641182355544286144497553839456178834094112919551360418930342605809158581305222047021707717278896070031970398310614597 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G015082P01AtanSeries.hi) = q11EdgeS002G015082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G015082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_39a862145cf91058 : q11EdgeS002G015082P01AtanPositive.lo = N3.frac (535711623874041977160114748074560441193619400395914491805112148748426318712660293625249180844057568880026572774809775138818200837539256783505646853147821691640104241507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G015082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e97f95dec31da563 : q11EdgeS002G015082P01AtanPositive.hi = N3.frac (535711623874369860492870046876193155530564685336332996478322582026506765867911591432672403209008680956737573960751018586953833745251642048093983371009867450254754919306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G015082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P01AtanPositive_exact : atanP q11EdgeS002G015082P01AtanMagnitude = q11EdgeS002G015082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G015082P01AtanMagnitude q11EdgeS002G015082P01AtanReduced q11EdgeS002G015082P01AtanShifted q11EdgeS002G015082P01AtanPositive
    q11EdgeS002G015082P01AtanReduced_exact q11EdgeS002G015082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P01AtanMagnitude = N3.frac (5071430207641703937527) (420093979225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (420093979225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 420093979224999999999 rfl
  have hInt7 : (1 : Int) * 420093979225000000000 < (5071430207641703937527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4651336228416703937526 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G015082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G015082P01AtanShifted.lo = N3.frac (1559839826644873528651182653162070606931040470403234078773105519806598337223910780626290541681172559566162236441473983319079719164784395285093515216135010747) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f012bba9b2a311ca
  have hBridge24 : q11EdgeS002G015082P01AtanShifted.hi = N3.frac (1559839826662064058233175739816195565617641182355544286144497553839456178834094112919551360418930342605809158581305222047021707717278896070031970398310614597) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_00674b81bf110467
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1559839826662064058233175739816195565617641182355544286144497553839456178834094112919551360418930342605809158581305222047021707717278896070031970398310614597 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (535711623874041977160114748074560441193619400395914491805112148748426318712660293625249180844057568880026572774809775138818200837539256783505646853147821691640104241507471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G015082P01AtanShifted.hi) = N3.frac (535711623874041977160114748074560441193619400395914491805112148748426318712660293625249180844057568880026572774809775138818200837539256783505646853147821691640104241507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1559839826644873528651182653162070606931040470403234078773105519806598337223910780626290541681172559566162236441473983319079719164784395285093515216135010747 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (535711623874369860492870046876193155530564685336332996478322582026506765867911591432672403209008680956737573960751018586953833745251642048093983371009867450254754919306097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G015082P01AtanShifted.lo) = N3.frac (535711623874369860492870046876193155530564685336332996478322582026506765867911591432672403209008680956737573960751018586953833745251642048093983371009867450254754919306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G015082P01AtanPositive.lo = N3.frac (535711623874041977160114748074560441193619400395914491805112148748426318712660293625249180844057568880026572774809775138818200837539256783505646853147821691640104241507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_39a862145cf91058
  have hBridge46 : q11EdgeS002G015082P01AtanPositive.hi = N3.frac (535711623874369860492870046876193155530564685336332996478322582026506765867911591432672403209008680956737573960751018586953833745251642048093983371009867450254754919306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e97f95dec31da563
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (535711623874041977160114748074560441193619400395914491805112148748426318712660293625249180844057568880026572774809775138818200837539256783505646853147821691640104241507471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (535711623874041977160114748074560441193619400395914491805112148748426318712660293625249180844057568880026572774809775138818200837539256783505646853147821691640104241507471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G015082P01AtanShifted.hi) = q11EdgeS002G015082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (535711623874369860492870046876193155530564685336332996478322582026506765867911591432672403209008680956737573960751018586953833745251642048093983371009867450254754919306097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (535711623874369860492870046876193155530564685336332996478322582026506765867911591432672403209008680956737573960751018586953833745251642048093983371009867450254754919306097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G015082P01AtanShifted.lo) = q11EdgeS002G015082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G015082P01AtanValue_exact : atanI q11EdgeS002G015082P01AtanArgument = q11EdgeS002G015082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G015082P01AtanArgument q11EdgeS002G015082P01AtanMagnitude q11EdgeS002G015082P01AtanPositive q11EdgeS002G015082P01AtanValue
    q11EdgeS002G015082P01AtanMagnitude_exact q11EdgeS002G015082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P01AtanArgument = N3.frac (5071430207641703937527) (420093979225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (420093979225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 420093979224999999999 rfl
  have hInt7 : (0 : Int) * 420093979225000000000 ≤ (5071430207641703937527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5071430207641703937527 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G015082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G015082P01AtanPositive.lo = N3.frac (535711623874041977160114748074560441193619400395914491805112148748426318712660293625249180844057568880026572774809775138818200837539256783505646853147821691640104241507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_39a862145cf91058
  have hBridge10 : q11EdgeS002G015082P01AtanPositive.hi = N3.frac (535711623874369860492870046876193155530564685336332996478322582026506765867911591432672403209008680956737573960751018586953833745251642048093983371009867450254754919306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e97f95dec31da563
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1636237798741 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (535711623874041977160114748074560441193619400395914491805112148748426318712660293625249180844057568880026572774809775138818200837539256783505646853147821691640104241507471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 102549808561890651357882555461020476584141351626949774602846170559349775600398440650872662310752548961835074855577954779120106199405861708158200639089745742201263275114496 rfl
  have hInt13 : (535711623874041977160114748074560441193619400395914491805112148748426318712660293625249180844057568880026572774809775138818200837539256783505646853147821691640104241507471 : Int) * 1099511627776 < ((1636237798741 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 257435249867508056002332605412024454596519392914089906652707686071241891535950595786424460025234640390854599672073274221393056205646402769593712264385454257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G015082P01AtanPositive.lo) = N3.frac (1636237798741) 1099511627776 := root129_rdn_cert (1636237798741 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1636237798743 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (535711623874369860492870046876193155530564685336332996478322582026506765867911591432672403209008680956737573960751018586953833745251642048093983371009867450254754919306097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 103076287050890388470115261695898325691169854999376526715764426277061147040496402844181110100690053890068430681031496565443650497511932528967919199405887210190240871350271 rfl
  have hInt17 : (535711623874369860492870046876193155530564685336332996478322582026506765867911591432672403209008680956737573960751018586953833745251642048093983371009867450254754919306097 : Int) * 1099511627776 ≤ (1636237798743 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 256908771378508318890099899177146605489490889541663154539789430353530520095852633593116012235297135462621243846619732435069511907540331948783993704069312789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G015082P01AtanPositive.hi) = N3.frac (1636237798743) 1099511627776 := root129_rup_cert (1636237798743 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G015082P01AtanValue.lo = N3.frac (1636237798741) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G015082P01AtanValue.hi = N3.frac (1636237798743) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1636237798741 : Int) * 1099511627776 = (1636237798741 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G015082P01AtanPositive.lo) = q11EdgeS002G015082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1636237798743 : Int) * 1099511627776 = (1636237798743 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G015082P01AtanPositive.hi) = q11EdgeS002G015082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G015082P01 : EV := ⟨⟨((-380132739539 : Rat) / 1099511627776), ((-23758296221 : Rat) / 68719476736)⟩, ⟨((1551149795553 : Rat) / 2199023255552), ((1551149795555 : Rat) / 2199023255552)⟩, ⟨((1636237798741 : Rat) / 1099511627776), ((1636237798743 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G015082P01AtU_exact : edge q11EdgeS002G015082P01U q11EdgeS002G015082Y = q11EdgeS002G015082P01 := by
  refine q11Edge082_exact q11EdgeS002G015082P01U q11EdgeS002G015082Y q11EdgeS002G015082P01LogArgument q11EdgeS002G015082P01AtanArgument q11EdgeS002G015082P01LogValue q11EdgeS002G015082P01AtanValue q11EdgeS002G015082P01
    q11EdgeS002G015082P01LogArgument_exact q11EdgeS002G015082P01AtanArgument_exact q11EdgeS002G015082P01LogValue_exact q11EdgeS002G015082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P01U = N3.frac (5071430207641703937527) (2513461143104143302500) := rfl
  have hBridge5 : q11EdgeS002G015082Y = N3.frac (168037591690000000) (1005384457241657321) := rfl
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
  have hInt17 : 0 < (2513461143104143302500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2513461143104143302499 rfl
  have hInt18 : (0 : Int) * 2513461143104143302500 ≤ (5071430207641703937527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5071430207641703937527 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G015082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1005384457241657321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1005384457241657320 rfl
  have hInt22 : (0 : Int) * 1005384457241657321 ≤ (168037591690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168037591690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G015082P01LogValue.lo = N3.frac (1551149795553) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G015082P01LogValue.hi = N3.frac (1551149795555) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1551149795553 : Int) * (2199023255552 : Int) = (1551149795553 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P01LogValue.lo) = N3.frac (1551149795553) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1551149795555 : Int) * (2199023255552 : Int) = (1551149795555 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P01LogValue.hi) = N3.frac (1551149795555) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G015082P01AtanValue.lo = N3.frac (1636237798741) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G015082P01AtanValue.hi = N3.frac (1636237798743) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1551149795553 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-647873459999 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P01LogValue.lo) - (1 : Rat)) = N3.frac (-647873459999) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2513461143104143302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5527159505612324560043486740480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5071430207641703937527 : Int) * (-647873459999 : Int) * (5527159505612324560043486740480000 : Int) = (-3285645035768277740093599629482473 : Int) * 2513461143104143302500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P01LogValue.lo) - (1 : Rat))) = N3.frac (-3285645035768277740093599629482473) (5527159505612324560043486740480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8636186727519257125067948032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (168037591690000000 : Int) * (1636237798741 : Int) * (8636186727519257125067948032 : Int) = (2148042649473316828611640625 : Int) * 1005384457241657321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G015082Y * q11EdgeS002G015082P01AtanValue.lo) = N3.frac (2148042649473316828611640625) (8636186727519257125067948032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5527159505612324560043486740480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8636186727519257125067948032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5527159505612324560043486740480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3285645035768277740093599629482473 : Int) * 8636186727519257125067948032 + (2148042649473316828611640625 : Int) * 5527159505612324560043486740480000) * (5527159505612324560043486740480000 : Int) = (-1910897740105354969782149629482473 : Int) * 5527159505612324560043486740480000 * 8636186727519257125067948032 := rfl
  have hBridge57 : ((q11EdgeS002G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P01AtanValue.lo)) = N3.frac (-1910897740105354969782149629482473) (5527159505612324560043486740480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1551149795555 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-647873459997 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P01LogValue.hi) - (1 : Rat)) = N3.frac (-647873459997) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2513461143104143302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5527159505612324560043486740480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5071430207641703937527 : Int) * (-647873459997 : Int) * (5527159505612324560043486740480000 : Int) = (-3285645035758134879678316221607419 : Int) * 2513461143104143302500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P01LogValue.hi) - (1 : Rat))) = N3.frac (-3285645035758134879678316221607419) (5527159505612324560043486740480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8636186727519257125067948032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (168037591690000000 : Int) * (1636237798743 : Int) * (8636186727519257125067948032 : Int) = (2148042649475942415981796875 : Int) * 1005384457241657321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G015082Y * q11EdgeS002G015082P01AtanValue.hi) = N3.frac (2148042649475942415981796875) (8636186727519257125067948032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5527159505612324560043486740480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8636186727519257125067948032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5527159505612324560043486740480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3285645035758134879678316221607419 : Int) * 8636186727519257125067948032 + (2148042649475942415981796875 : Int) * 5527159505612324560043486740480000) * (5527159505612324560043486740480000 : Int) = (-1910897740093531733449966221607419 : Int) * 5527159505612324560043486740480000 * 8636186727519257125067948032 := rfl
  have hBridge77 : ((q11EdgeS002G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P01AtanValue.hi)) = N3.frac (-1910897740093531733449966221607419) (5527159505612324560043486740480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5527159505612324560043486740480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-380132739539 : Int) * 5527159505612324560043486740480000 ≤ (-1910897740105354969782149629482473 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 719140131880880411614759146749952 rfl
  have hInt80 : (-1910897740105354969782149629482473 : Int) * 1099511627776 < ((-380132739539 : Int)+1) * 5527159505612324560043486740480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4808019373731444148428727593730047 rfl
  have hBridge81 : (rdn ((q11EdgeS002G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P01AtanValue.lo))) = N3.frac (-380132739539) 1099511627776 := root129_rdn_cert (-380132739539 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5527159505612324560043486740480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-380132739536 : Int)-1) * 5527159505612324560043486740480000 < (-1910897740093531733449966221607419 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2664606945835553940407346429689855 rfl
  have hInt84 : (-1910897740093531733449966221607419 : Int) * 1099511627776 ≤ (-380132739536 : Int) * 5527159505612324560043486740480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2862552559776770619636140310790144 rfl
  have hBridge85 : (rup ((q11EdgeS002G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P01AtanValue.hi))) = N3.frac (-380132739536) 1099511627776 := root129_rup_cert (-380132739536 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G015082P01.g.lo = N3.frac (-380132739539) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-380132739539 : Int) * 1099511627776 = (-380132739539 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P01AtanValue.lo))) = q11EdgeS002G015082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G015082P01.g.hi = N3.frac (-23758296221) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-380132739536 : Int) * 68719476736 = (-23758296221 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P01AtanValue.hi))) = q11EdgeS002G015082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G015082P01.l.lo = N3.frac (1551149795553) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1551149795553 : Int) * 2199023255552 = (1551149795553 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P01LogValue.lo) = q11EdgeS002G015082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G015082P01.l.hi = N3.frac (1551149795555) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1551149795555 : Int) * 2199023255552 = (1551149795555 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P01LogValue.hi) = q11EdgeS002G015082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G015082P01.a.lo = N3.frac (1636237798741) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1636237798741 : Int) * 1099511627776 = (1636237798741 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G015082P01AtanValue.lo = q11EdgeS002G015082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G015082P01.a.hi = N3.frac (1636237798743) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1636237798743 : Int) * 1099511627776 = (1636237798743 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G015082P01AtanValue.hi = q11EdgeS002G015082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G015082P01_exact : edge (q11EdgeS002G015082X - pinnedEdge 1) q11EdgeS002G015082Y = q11EdgeS002G015082P01 := by
  rw [q11EdgeS002G015082P01U_exact]
  exact q11EdgeS002G015082P01AtU_exact

end Li2Lean.P0.Q11Data
end
