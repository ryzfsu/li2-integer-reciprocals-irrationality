/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G026.Coordinates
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
def q11EdgeS003G026082P06U : Rat := ((429826636060034133009 : Rat) / 320910158181156205000)
def q11EdgeS003G026082P06LogArgument : Rat := ((198533346603497926951630402574142303394081 : Rat) / 102983329623854696771278350610002025000000)
def q11EdgeS003G026082P06AtanArgument : Rat := ((429826636060034133009 : Rat) / 117398507387500000000)
theorem q11EdgeS003G026082P06U_exact : q11EdgeS003G026082X - pinnedEdge 6 = q11EdgeS003G026082P06U := by
  have hBridge1 : q11EdgeS003G026082X = N3.frac (750736794241190338009) (320910158181156205000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((750736794241190338009 : Int) * 32 - (32 : Int) * 320910158181156205000) * (320910158181156205000 : Int) = (429826636060034133009 : Int) * 320910158181156205000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G026082X - pinnedEdge 6) = N3.frac (429826636060034133009) (320910158181156205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G026082P06U = N3.frac (429826636060034133009) (320910158181156205000) := rfl
  have hInt9 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (429826636060034133009 : Int) * 320910158181156205000 = (429826636060034133009 : Int) * 320910158181156205000 := rfl
  have hBridge12 : (q11EdgeS003G026082X - pinnedEdge 6) = q11EdgeS003G026082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G026082P06LogArgument_exact : q11EdgeS003G026082P06U ^ 2 + q11EdgeS003G026082Y ^ 2 = q11EdgeS003G026082P06LogArgument := by
  have hBridge1 : q11EdgeS003G026082P06U = N3.frac (429826636060034133009) (320910158181156205000) := rfl
  have hInt2 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (429826636060034133009 : Int) * (429826636060034133009 : Int) * (102983329623854696771278350610002025000000 : Int) = (184750937066685034876474152574142303394081 : Int) * 320910158181156205000 * 320910158181156205000 := rfl
  have hBridge6 : (q11EdgeS003G026082P06U * q11EdgeS003G026082P06U) = N3.frac (184750937066685034876474152574142303394081) (102983329623854696771278350610002025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P06U ^ 2) = (q11EdgeS003G026082P06U * q11EdgeS003G026082P06U) := pow_two q11EdgeS003G026082P06U
  have hBridge8 : (q11EdgeS003G026082P06U ^ 2) = N3.frac (184750937066685034876474152574142303394081) (102983329623854696771278350610002025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082Y = N3.frac (23479701477500000) (64182031636231241) := rfl
  have hInt10 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4119333184954187870851134024400081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23479701477500000 : Int) * (23479701477500000 : Int) * (4119333184954187870851134024400081 : Int) = (551296381472515683006250000000000 : Int) * 64182031636231241 * 64182031636231241 := rfl
  have hBridge14 : (q11EdgeS003G026082Y * q11EdgeS003G026082Y) = N3.frac (551296381472515683006250000000000) (4119333184954187870851134024400081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G026082Y ^ 2) = (q11EdgeS003G026082Y * q11EdgeS003G026082Y) := pow_two q11EdgeS003G026082Y
  have hBridge16 : (q11EdgeS003G026082Y ^ 2) = N3.frac (551296381472515683006250000000000) (4119333184954187870851134024400081) := hBridge15.trans hBridge14
  have hInt17 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4119333184954187870851134024400081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((184750937066685034876474152574142303394081 : Int) * 4119333184954187870851134024400081 + (551296381472515683006250000000000 : Int) * 102983329623854696771278350610002025000000) * (102983329623854696771278350610002025000000 : Int) = (198533346603497926951630402574142303394081 : Int) * 102983329623854696771278350610002025000000 * 4119333184954187870851134024400081 := rfl
  have hBridge21 : ((q11EdgeS003G026082P06U ^ 2) + (q11EdgeS003G026082Y ^ 2)) = N3.frac (198533346603497926951630402574142303394081) (102983329623854696771278350610002025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G026082P06LogArgument = N3.frac (198533346603497926951630402574142303394081) (102983329623854696771278350610002025000000) := rfl
  have hInt23 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (198533346603497926951630402574142303394081 : Int) * 102983329623854696771278350610002025000000 = (198533346603497926951630402574142303394081 : Int) * 102983329623854696771278350610002025000000 := rfl
  have hBridge26 : ((q11EdgeS003G026082P06U ^ 2) + (q11EdgeS003G026082Y ^ 2)) = q11EdgeS003G026082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G026082P06AtanArgument_exact : q11EdgeS003G026082P06U / q11EdgeS003G026082Y = q11EdgeS003G026082P06AtanArgument := by
  have hBridge1 : q11EdgeS003G026082P06U = N3.frac (429826636060034133009) (320910158181156205000) := rfl
  have hBridge2 : q11EdgeS003G026082Y = N3.frac (23479701477500000) (64182031636231241) := rfl
  have hInt3 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (23479701477500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (429826636060034133009 : Int) * 64182031636231241 * (117398507387500000000 : Int) = (429826636060034133009 : Int) * 320910158181156205000 * (23479701477500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G026082P06U / q11EdgeS003G026082Y) = N3.frac (429826636060034133009) (117398507387500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G026082P06AtanArgument = N3.frac (429826636060034133009) (117398507387500000000) := rfl
  have hInt10 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (429826636060034133009 : Int) * 117398507387500000000 = (429826636060034133009 : Int) * 117398507387500000000 := rfl
  have hBridge13 : (q11EdgeS003G026082P06U / q11EdgeS003G026082Y) = q11EdgeS003G026082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G026082P06LogK : Int := 1
def q11EdgeS003G026082P06LogDown : Rat := ((529915190859 : Rat) / 549755813888)
def q11EdgeS003G026082P06LogUp : Rat := ((1059830381719 : Rat) / 1099511627776)
def q11EdgeS003G026082P06LogY : Rat := ((-19840623029 : Rat) / 1079671004747)
theorem q11EdgeS003G026082P06LogK_exact : logRed q11EdgeS003G026082P06LogArgument = q11EdgeS003G026082P06LogK := by
  have hBridge1 : q11EdgeS003G026082P06LogArgument = N3.frac (198533346603497926951630402574142303394081) (102983329623854696771278350610002025000000) := rfl
  have hInt2 : (102983329623854696771278350610002025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (26101521756483376906791823320535145500321 : Int) * 198533346603497926951630402574142303394081 + (-50319041777789934630105817571091544852767 : Int) * 102983329623854696771278350610002025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G026082P06LogArgument.num = (198533346603497926951630402574142303394081 : Int) ∧ q11EdgeS003G026082P06LogArgument.den = (102983329623854696771278350610002025000000 : Nat) := N3.canonical hInt2 (26101521756483376906791823320535145500321) (-50319041777789934630105817571091544852767) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 198533346603497926951630402574142303394081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (198533346603497926951630402574142303394081 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 198533346603497926951630402574142303394081 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 102983329623854696771278350610002025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (102983329623854696771278350610002025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 102983329623854696771278350610002025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (205966659247709393542556701220004050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (198533346603497926951630402574142303394081 : Int) * 1 * (205966659247709393542556701220004050000000 : Int) = (198533346603497926951630402574142303394081 : Int) * 102983329623854696771278350610002025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G026082P06LogArgument / pow2z (1 : Int)) = N3.frac (198533346603497926951630402574142303394081) (205966659247709393542556701220004050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (205966659247709393542556701220004050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205966659247709393542556701220004049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (198533346603497926951630402574142303394081 : Int) * 3 ≤ (4 : Int) * 205966659247709393542556701220004050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 228266597180343793315335597157589289817757 rfl
  have hBridge42 : (q11EdgeS003G026082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (205966659247709393542556701220004050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205966659247709393542556701220004049999999 rfl
  have hInt45 : (2 : Int) * 205966659247709393542556701220004050000000 ≤ (198533346603497926951630402574142303394081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 183666721315074993769777805282418810182243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G026082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G026082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G026082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 198533346603497926951630402574142303394081 : Int) - (Nat.log2 102983329623854696771278350610002025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G026082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G026082P06LogDown_exact : rdn (q11EdgeS003G026082P06LogArgument / pow2z q11EdgeS003G026082P06LogK) = q11EdgeS003G026082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G026082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G026082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G026082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P06LogArgument = N3.frac (198533346603497926951630402574142303394081) (102983329623854696771278350610002025000000) := rfl
  have hInt10 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (205966659247709393542556701220004050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (198533346603497926951630402574142303394081 : Int) * 1 * (205966659247709393542556701220004050000000 : Int) = (198533346603497926951630402574142303394081 : Int) * 102983329623854696771278350610002025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P06LogArgument / pow2z q11EdgeS003G026082P06LogK) = N3.frac (198533346603497926951630402574142303394081) (205966659247709393542556701220004050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (205966659247709393542556701220004050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1059830381718 : Int) * 205966659247709393542556701220004050000000 ≤ (198533346603497926951630402574142303394081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147725242686532619769615922882092013593856 rfl
  have hInt18 : (198533346603497926951630402574142303394081 : Int) * 1099511627776 < ((1059830381718 : Int)+1) * 205966659247709393542556701220004050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58241416561176773772940778337912036406143 rfl
  have hBridge19 : (rdn (q11EdgeS003G026082P06LogArgument / pow2z q11EdgeS003G026082P06LogK)) = N3.frac (1059830381718) 1099511627776 := root129_rdn_cert (1059830381718 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G026082P06LogDown = N3.frac (529915190859) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1059830381718 : Int) * 549755813888 = (529915190859 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G026082P06LogArgument / pow2z q11EdgeS003G026082P06LogK)) = q11EdgeS003G026082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G026082P06LogUp_exact : rup (q11EdgeS003G026082P06LogArgument / pow2z q11EdgeS003G026082P06LogK) = q11EdgeS003G026082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G026082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G026082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G026082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P06LogArgument = N3.frac (198533346603497926951630402574142303394081) (102983329623854696771278350610002025000000) := rfl
  have hInt10 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (205966659247709393542556701220004050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (198533346603497926951630402574142303394081 : Int) * 1 * (205966659247709393542556701220004050000000 : Int) = (198533346603497926951630402574142303394081 : Int) * 102983329623854696771278350610002025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P06LogArgument / pow2z q11EdgeS003G026082P06LogK) = N3.frac (198533346603497926951630402574142303394081) (205966659247709393542556701220004050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (205966659247709393542556701220004050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1059830381719 : Int)-1) * 205966659247709393542556701220004050000000 < (198533346603497926951630402574142303394081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147725242686532619769615922882092013593855 rfl
  have hInt18 : (198533346603497926951630402574142303394081 : Int) * 1099511627776 ≤ (1059830381719 : Int) * 205966659247709393542556701220004050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58241416561176773772940778337912036406144 rfl
  have hBridge19 : (rup (q11EdgeS003G026082P06LogArgument / pow2z q11EdgeS003G026082P06LogK)) = N3.frac (1059830381719) 1099511627776 := root129_rup_cert (1059830381719 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G026082P06LogUp = N3.frac (1059830381719) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1059830381719 : Int) * 1099511627776 = (1059830381719 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G026082P06LogArgument / pow2z q11EdgeS003G026082P06LogK)) = q11EdgeS003G026082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G026082P06LogY_exact : logCoordinate q11EdgeS003G026082P06LogDown = q11EdgeS003G026082P06LogY := by
  have hBridge1 : q11EdgeS003G026082P06LogDown = N3.frac (529915190859) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((529915190859 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-19840623029 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G026082P06LogDown - (1 : Rat)) = N3.frac (-19840623029) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((529915190859 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1079671004747 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G026082P06LogDown + (1 : Rat)) = N3.frac (1079671004747) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1079671004747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1079671004747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-19840623029 : Int) * 549755813888 * (1079671004747 : Int) = (-19840623029 : Int) * 549755813888 * (1079671004747 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G026082P06LogDown - (1 : Rat)) / (q11EdgeS003G026082P06LogDown + (1 : Rat))) = N3.frac (-19840623029) (1079671004747) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G026082P06LogDown = ((q11EdgeS003G026082P06LogDown - (1 : Rat)) / (q11EdgeS003G026082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G026082P06LogDown = N3.frac (-19840623029) (1079671004747) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G026082P06LogY = N3.frac (-19840623029) (1079671004747) := rfl
  have hInt23 : (1079671004747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1079671004747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-19840623029 : Int) * 1079671004747 = (-19840623029 : Int) * 1079671004747 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G026082P06LogDown = q11EdgeS003G026082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G026082P06LogH0 : Rat := ((7458757980940429345952001347774451804272182943939120593769433180656927844344158541405298605956967609485769239369734718264972 : Rat) / 7457918304225316063320049839438306583514692419363721059864872061642642271586373529228803139913538769017740679958571424154785)
def q11EdgeS003G026082P06LogH1 : Rat := ((2133052274581173308909813090362209067653128679015207535890087261603396201560409761625407558064354307 : Rat) / 6397860186468484175830413715622424642985813322156988753801376801791383780322396966887032722206693865)
def q11EdgeS003G026082P06LogH2 : Rat := ((1097960297910052745746636288763264374483702150901418655363830746225892875872 : Rat) / 5488477252748665268919170071238804448709913933236654471797655212268727855985)
def q11EdgeS003G026082P06LogH3 : Rat := ((134559707129790335104506506455921878071633912281535 : Rat) / 941670548464021947171899324140308107171014873172133)
def q11EdgeS003G026082P06LogH4 : Rat := ((12826127116304971428087668 : Rat) / 115403258370648253156866891)
def q11EdgeS003G026082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G026082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G026082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G026082P06LogP1 : Rat := ((393650322178885134841 : Rat) / 1165689478491396496534009)
def q11EdgeS003G026082P06LogP2 : Rat := ((154960576151540065894346029071082752095281 : Rat) / 1358831960265543935312986037720502319150093612081)
def q11EdgeS003G026082P06LogP3 : Rat := ((61000280727079411295117825860577200920847084412915716964785321 : Rat) / 1583976119119383915993988476547995511893193054325152805713609007869762729)
def q11EdgeS003G026082P06LogP4 : Rat := ((24012780161217247819096023187598192972402260744721533005194741623737175395702468961 : Rat) / 1846424296239100772245429643758275510241215965990472944820022165019158378159421924065521709150561)
def q11EdgeS003G026082P06LogP5 : Rat := ((9452638646873910932987584371531400352844652444483708272841290223521435246715134229697359134005102170201 : Rat) / 2152357374956801172675339059000954280956621188849558747435749512739579299159126559661992248171295460033979994216037929049)
def q11EdgeS003G026082P06LogP6 : Rat := ((3721034248782495871119170350228011527288469844533269515815286172399586378598609005756074274645576374250628144820387617073041 : Rat) / 2508980345940504704868612308224492593894380424150105331648104452116594856029761867937804140013947809519857817015247400150476774491087410757527441)
theorem q11EdgeS003G026082P06LogH6_exact : hsum (q11EdgeS003G026082P06LogY ^ 2) 6 0 = q11EdgeS003G026082P06LogH6 := by
  have hBridge1 : q11EdgeS003G026082P06LogY = N3.frac (-19840623029) (1079671004747) := rfl
  have hInt2 : (1079671004747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1079671004747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1165689478491396496534009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19840623029 : Int) * (-19840623029 : Int) * (1165689478491396496534009 : Int) = (393650322178885134841 : Int) * 1079671004747 * 1079671004747 := rfl
  have hBridge6 : (q11EdgeS003G026082P06LogY * q11EdgeS003G026082P06LogY) = N3.frac (393650322178885134841) (1165689478491396496534009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P06LogY ^ 2) = (q11EdgeS003G026082P06LogY * q11EdgeS003G026082P06LogY) := pow_two q11EdgeS003G026082P06LogY
  have hBridge8 : (q11EdgeS003G026082P06LogY ^ 2) = N3.frac (393650322178885134841) (1165689478491396496534009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G026082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G026082P06LogH5_exact : hsum (q11EdgeS003G026082P06LogY ^ 2) 5 1 = q11EdgeS003G026082P06LogH5 := by
  have hBridge1 : q11EdgeS003G026082P06LogY = N3.frac (-19840623029) (1079671004747) := rfl
  have hInt2 : (1079671004747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1079671004747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1165689478491396496534009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19840623029 : Int) * (-19840623029 : Int) * (1165689478491396496534009 : Int) = (393650322178885134841 : Int) * 1079671004747 * 1079671004747 := rfl
  have hBridge6 : (q11EdgeS003G026082P06LogY * q11EdgeS003G026082P06LogY) = N3.frac (393650322178885134841) (1165689478491396496534009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P06LogY ^ 2) = (q11EdgeS003G026082P06LogY * q11EdgeS003G026082P06LogY) := pow_two q11EdgeS003G026082P06LogY
  have hBridge8 : (q11EdgeS003G026082P06LogY ^ 2) = N3.frac (393650322178885134841) (1165689478491396496534009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1165689478491396496534009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (393650322178885134841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1165689478491396496534009 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G026082P06LogY ^ 2) * q11EdgeS003G026082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G026082P06LogY ^ 2) * q11EdgeS003G026082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G026082P06LogY ^ 2) * q11EdgeS003G026082P06LogH6)) = q11EdgeS003G026082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P06LogY ^ 2) 5 0 q11EdgeS003G026082P06LogH6 q11EdgeS003G026082P06LogH5 q11EdgeS003G026082P06LogH6_exact hBridge32
theorem q11EdgeS003G026082P06LogH4_exact : hsum (q11EdgeS003G026082P06LogY ^ 2) 4 2 = q11EdgeS003G026082P06LogH4 := by
  have hBridge1 : q11EdgeS003G026082P06LogY = N3.frac (-19840623029) (1079671004747) := rfl
  have hInt2 : (1079671004747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1079671004747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1165689478491396496534009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19840623029 : Int) * (-19840623029 : Int) * (1165689478491396496534009 : Int) = (393650322178885134841 : Int) * 1079671004747 * 1079671004747 := rfl
  have hBridge6 : (q11EdgeS003G026082P06LogY * q11EdgeS003G026082P06LogY) = N3.frac (393650322178885134841) (1165689478491396496534009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P06LogY ^ 2) = (q11EdgeS003G026082P06LogY * q11EdgeS003G026082P06LogY) := pow_two q11EdgeS003G026082P06LogY
  have hBridge8 : (q11EdgeS003G026082P06LogY ^ 2) = N3.frac (393650322178885134841) (1165689478491396496534009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P06LogH4 = N3.frac (12826127116304971428087668) (115403258370648253156866891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1165689478491396496534009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12822584263405361461874099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (393650322178885134841 : Int) * (1 : Int) * (12822584263405361461874099 : Int) = (393650322178885134841 : Int) * 1165689478491396496534009 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G026082P06LogY ^ 2) * q11EdgeS003G026082P06LogH5) = N3.frac (393650322178885134841) (12822584263405361461874099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12822584263405361461874099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (115403258370648253156866891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12822584263405361461874099 + (393650322178885134841 : Int) * 9) * (115403258370648253156866891 : Int) = (12826127116304971428087668 : Int) * 9 * 12822584263405361461874099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G026082P06LogY ^ 2) * q11EdgeS003G026082P06LogH5)) = N3.frac (12826127116304971428087668) (115403258370648253156866891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (115403258370648253156866891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (115403258370648253156866891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12826127116304971428087668 : Int) * 115403258370648253156866891 = (12826127116304971428087668 : Int) * 115403258370648253156866891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G026082P06LogY ^ 2) * q11EdgeS003G026082P06LogH5)) = q11EdgeS003G026082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P06LogY ^ 2) 4 1 q11EdgeS003G026082P06LogH5 q11EdgeS003G026082P06LogH4 q11EdgeS003G026082P06LogH5_exact hBridge32
theorem q11EdgeS003G026082P06LogH3_exact : hsum (q11EdgeS003G026082P06LogY ^ 2) 3 3 = q11EdgeS003G026082P06LogH3 := by
  have hBridge1 : q11EdgeS003G026082P06LogY = N3.frac (-19840623029) (1079671004747) := rfl
  have hInt2 : (1079671004747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1079671004747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1165689478491396496534009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19840623029 : Int) * (-19840623029 : Int) * (1165689478491396496534009 : Int) = (393650322178885134841 : Int) * 1079671004747 * 1079671004747 := rfl
  have hBridge6 : (q11EdgeS003G026082P06LogY * q11EdgeS003G026082P06LogY) = N3.frac (393650322178885134841) (1165689478491396496534009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P06LogY ^ 2) = (q11EdgeS003G026082P06LogY * q11EdgeS003G026082P06LogY) := pow_two q11EdgeS003G026082P06LogY
  have hBridge8 : (q11EdgeS003G026082P06LogY ^ 2) = N3.frac (393650322178885134841) (1165689478491396496534009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P06LogH3 = N3.frac (134559707129790335104506506455921878071633912281535) (941670548464021947171899324140308107171014873172133) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P06LogH4 = N3.frac (12826127116304971428087668) (115403258370648253156866891) := rfl
  have hInt19 : (1165689478491396496534009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (115403258370648253156866891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (134524364066288849595985617734329729595859267596019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (393650322178885134841 : Int) * (12826127116304971428087668 : Int) * (134524364066288849595985617734329729595859267596019 : Int) = (5049009071640786931555531656021210824949240788 : Int) * 1165689478491396496534009 * 115403258370648253156866891 := rfl
  have hBridge23 : ((q11EdgeS003G026082P06LogY ^ 2) * q11EdgeS003G026082P06LogH4) = N3.frac (5049009071640786931555531656021210824949240788) (134524364066288849595985617734329729595859267596019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (134524364066288849595985617734329729595859267596019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (941670548464021947171899324140308107171014873172133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 134524364066288849595985617734329729595859267596019 + (5049009071640786931555531656021210824949240788 : Int) * 7) * (941670548464021947171899324140308107171014873172133 : Int) = (134559707129790335104506506455921878071633912281535 : Int) * 7 * 134524364066288849595985617734329729595859267596019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G026082P06LogY ^ 2) * q11EdgeS003G026082P06LogH4)) = N3.frac (134559707129790335104506506455921878071633912281535) (941670548464021947171899324140308107171014873172133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (941670548464021947171899324140308107171014873172133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (941670548464021947171899324140308107171014873172133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (134559707129790335104506506455921878071633912281535 : Int) * 941670548464021947171899324140308107171014873172133 = (134559707129790335104506506455921878071633912281535 : Int) * 941670548464021947171899324140308107171014873172133 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G026082P06LogY ^ 2) * q11EdgeS003G026082P06LogH4)) = q11EdgeS003G026082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P06LogY ^ 2) 3 2 q11EdgeS003G026082P06LogH4 q11EdgeS003G026082P06LogH3 q11EdgeS003G026082P06LogH4_exact hBridge32
theorem q11EdgeS003G026082P06LogH2_exact : hsum (q11EdgeS003G026082P06LogY ^ 2) 2 4 = q11EdgeS003G026082P06LogH2 := by
  have hBridge1 : q11EdgeS003G026082P06LogY = N3.frac (-19840623029) (1079671004747) := rfl
  have hInt2 : (1079671004747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1079671004747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1165689478491396496534009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19840623029 : Int) * (-19840623029 : Int) * (1165689478491396496534009 : Int) = (393650322178885134841 : Int) * 1079671004747 * 1079671004747 := rfl
  have hBridge6 : (q11EdgeS003G026082P06LogY * q11EdgeS003G026082P06LogY) = N3.frac (393650322178885134841) (1165689478491396496534009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P06LogY ^ 2) = (q11EdgeS003G026082P06LogY * q11EdgeS003G026082P06LogY) := pow_two q11EdgeS003G026082P06LogY
  have hBridge8 : (q11EdgeS003G026082P06LogY ^ 2) = N3.frac (393650322178885134841) (1165689478491396496534009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P06LogH2 = N3.frac (1097960297910052745746636288763264374483702150901418655363830746225892875872) (5488477252748665268919170071238804448709913933236654471797655212268727855985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P06LogH3 = N3.frac (134559707129790335104506506455921878071633912281535) (941670548464021947171899324140308107171014873172133) := rfl
  have hInt19 : (1165689478491396496534009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (941670548464021947171899324140308107171014873172133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1097695450549733053783834014247760889741982786647330894359531042453745571197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (393650322178885134841 : Int) * (134559707129790335104506506455921878071633912281535 : Int) * (1097695450549733053783834014247760889741982786647330894359531042453745571197 : Int) = (52969472063938392560454903100696948343872850817552200859940754429460935 : Int) * 1165689478491396496534009 * 941670548464021947171899324140308107171014873172133 := rfl
  have hBridge23 : ((q11EdgeS003G026082P06LogY ^ 2) * q11EdgeS003G026082P06LogH3) = N3.frac (52969472063938392560454903100696948343872850817552200859940754429460935) (1097695450549733053783834014247760889741982786647330894359531042453745571197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1097695450549733053783834014247760889741982786647330894359531042453745571197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5488477252748665268919170071238804448709913933236654471797655212268727855985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1097695450549733053783834014247760889741982786647330894359531042453745571197 + (52969472063938392560454903100696948343872850817552200859940754429460935 : Int) * 5) * (5488477252748665268919170071238804448709913933236654471797655212268727855985 : Int) = (1097960297910052745746636288763264374483702150901418655363830746225892875872 : Int) * 5 * 1097695450549733053783834014247760889741982786647330894359531042453745571197 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G026082P06LogY ^ 2) * q11EdgeS003G026082P06LogH3)) = N3.frac (1097960297910052745746636288763264374483702150901418655363830746225892875872) (5488477252748665268919170071238804448709913933236654471797655212268727855985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5488477252748665268919170071238804448709913933236654471797655212268727855985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5488477252748665268919170071238804448709913933236654471797655212268727855985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1097960297910052745746636288763264374483702150901418655363830746225892875872 : Int) * 5488477252748665268919170071238804448709913933236654471797655212268727855985 = (1097960297910052745746636288763264374483702150901418655363830746225892875872 : Int) * 5488477252748665268919170071238804448709913933236654471797655212268727855985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G026082P06LogY ^ 2) * q11EdgeS003G026082P06LogH3)) = q11EdgeS003G026082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P06LogY ^ 2) 2 3 q11EdgeS003G026082P06LogH3 q11EdgeS003G026082P06LogH2 q11EdgeS003G026082P06LogH3_exact hBridge32
theorem q11EdgeS003G026082P06LogH1_exact : hsum (q11EdgeS003G026082P06LogY ^ 2) 1 5 = q11EdgeS003G026082P06LogH1 := by
  have hBridge1 : q11EdgeS003G026082P06LogY = N3.frac (-19840623029) (1079671004747) := rfl
  have hInt2 : (1079671004747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1079671004747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1165689478491396496534009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19840623029 : Int) * (-19840623029 : Int) * (1165689478491396496534009 : Int) = (393650322178885134841 : Int) * 1079671004747 * 1079671004747 := rfl
  have hBridge6 : (q11EdgeS003G026082P06LogY * q11EdgeS003G026082P06LogY) = N3.frac (393650322178885134841) (1165689478491396496534009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P06LogY ^ 2) = (q11EdgeS003G026082P06LogY * q11EdgeS003G026082P06LogY) := pow_two q11EdgeS003G026082P06LogY
  have hBridge8 : (q11EdgeS003G026082P06LogY ^ 2) = N3.frac (393650322178885134841) (1165689478491396496534009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P06LogH1 = N3.frac (2133052274581173308909813090362209067653128679015207535890087261603396201560409761625407558064354307) (6397860186468484175830413715622424642985813322156988753801376801791383780322396966887032722206693865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P06LogH2 = N3.frac (1097960297910052745746636288763264374483702150901418655363830746225892875872) (5488477252748665268919170071238804448709913933236654471797655212268727855985) := rfl
  have hInt19 : (1165689478491396496534009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5488477252748665268919170071238804448709913933236654471797655212268727855985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6397860186468484175830413715622424642985813322156988753801376801791383780322396966887032722206693865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (393650322178885134841 : Int) * (1097960297910052745746636288763264374483702150901418655363830746225892875872 : Int) * (6397860186468484175830413715622424642985813322156988753801376801791383780322396966887032722206693865 : Int) = (432212425011916966341851821400853324524238296211284622961661006268274786277439329729983995456352 : Int) * 1165689478491396496534009 * 5488477252748665268919170071238804448709913933236654471797655212268727855985 := rfl
  have hBridge23 : ((q11EdgeS003G026082P06LogY ^ 2) * q11EdgeS003G026082P06LogH2) = N3.frac (432212425011916966341851821400853324524238296211284622961661006268274786277439329729983995456352) (6397860186468484175830413715622424642985813322156988753801376801791383780322396966887032722206693865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6397860186468484175830413715622424642985813322156988753801376801791383780322396966887032722206693865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6397860186468484175830413715622424642985813322156988753801376801791383780322396966887032722206693865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6397860186468484175830413715622424642985813322156988753801376801791383780322396966887032722206693865 + (432212425011916966341851821400853324524238296211284622961661006268274786277439329729983995456352 : Int) * 3) * (6397860186468484175830413715622424642985813322156988753801376801791383780322396966887032722206693865 : Int) = (2133052274581173308909813090362209067653128679015207535890087261603396201560409761625407558064354307 : Int) * 3 * 6397860186468484175830413715622424642985813322156988753801376801791383780322396966887032722206693865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G026082P06LogY ^ 2) * q11EdgeS003G026082P06LogH2)) = N3.frac (2133052274581173308909813090362209067653128679015207535890087261603396201560409761625407558064354307) (6397860186468484175830413715622424642985813322156988753801376801791383780322396966887032722206693865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6397860186468484175830413715622424642985813322156988753801376801791383780322396966887032722206693865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6397860186468484175830413715622424642985813322156988753801376801791383780322396966887032722206693865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2133052274581173308909813090362209067653128679015207535890087261603396201560409761625407558064354307 : Int) * 6397860186468484175830413715622424642985813322156988753801376801791383780322396966887032722206693865 = (2133052274581173308909813090362209067653128679015207535890087261603396201560409761625407558064354307 : Int) * 6397860186468484175830413715622424642985813322156988753801376801791383780322396966887032722206693865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G026082P06LogY ^ 2) * q11EdgeS003G026082P06LogH2)) = q11EdgeS003G026082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P06LogY ^ 2) 1 4 q11EdgeS003G026082P06LogH2 q11EdgeS003G026082P06LogH1 q11EdgeS003G026082P06LogH2_exact hBridge32
theorem q11EdgeS003G026082P06LogH0_exact : hsum (q11EdgeS003G026082P06LogY ^ 2) 0 6 = q11EdgeS003G026082P06LogH0 := by
  have hBridge1 : q11EdgeS003G026082P06LogY = N3.frac (-19840623029) (1079671004747) := rfl
  have hInt2 : (1079671004747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1079671004747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1165689478491396496534009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19840623029 : Int) * (-19840623029 : Int) * (1165689478491396496534009 : Int) = (393650322178885134841 : Int) * 1079671004747 * 1079671004747 := rfl
  have hBridge6 : (q11EdgeS003G026082P06LogY * q11EdgeS003G026082P06LogY) = N3.frac (393650322178885134841) (1165689478491396496534009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P06LogY ^ 2) = (q11EdgeS003G026082P06LogY * q11EdgeS003G026082P06LogY) := pow_two q11EdgeS003G026082P06LogY
  have hBridge8 : (q11EdgeS003G026082P06LogY ^ 2) = N3.frac (393650322178885134841) (1165689478491396496534009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P06LogH0 = N3.frac (7458757980940429345952001347774451804272182943939120593769433180656927844344158541405298605956967609485769239369734718264972) (7457918304225316063320049839438306583514692419363721059864872061642642271586373529228803139913538769017740679958571424154785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P06LogH1 = N3.frac (2133052274581173308909813090362209067653128679015207535890087261603396201560409761625407558064354307) (6397860186468484175830413715622424642985813322156988753801376801791383780322396966887032722206693865) := rfl
  have hInt19 : (1165689478491396496534009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6397860186468484175830413715622424642985813322156988753801376801791383780322396966887032722206693865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7457918304225316063320049839438306583514692419363721059864872061642642271586373529228803139913538769017740679958571424154785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (393650322178885134841 : Int) * (2133052274581173308909813090362209067653128679015207535890087261603396201560409761625407558064354307 : Int) * (7457918304225316063320049839438306583514692419363721059864872061642642271586373529228803139913538769017740679958571424154785 : Int) = (839676715113282631951508336145220757490524575399533904561119014285572757785012176495466043428840468028559411163294110187 : Int) * 1165689478491396496534009 * 6397860186468484175830413715622424642985813322156988753801376801791383780322396966887032722206693865 := rfl
  have hBridge23 : ((q11EdgeS003G026082P06LogY ^ 2) * q11EdgeS003G026082P06LogH1) = N3.frac (839676715113282631951508336145220757490524575399533904561119014285572757785012176495466043428840468028559411163294110187) (7457918304225316063320049839438306583514692419363721059864872061642642271586373529228803139913538769017740679958571424154785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7457918304225316063320049839438306583514692419363721059864872061642642271586373529228803139913538769017740679958571424154785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7457918304225316063320049839438306583514692419363721059864872061642642271586373529228803139913538769017740679958571424154785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7457918304225316063320049839438306583514692419363721059864872061642642271586373529228803139913538769017740679958571424154785 + (839676715113282631951508336145220757490524575399533904561119014285572757785012176495466043428840468028559411163294110187 : Int) * 1) * (7457918304225316063320049839438306583514692419363721059864872061642642271586373529228803139913538769017740679958571424154785 : Int) = (7458757980940429345952001347774451804272182943939120593769433180656927844344158541405298605956967609485769239369734718264972 : Int) * 1 * 7457918304225316063320049839438306583514692419363721059864872061642642271586373529228803139913538769017740679958571424154785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G026082P06LogY ^ 2) * q11EdgeS003G026082P06LogH1)) = N3.frac (7458757980940429345952001347774451804272182943939120593769433180656927844344158541405298605956967609485769239369734718264972) (7457918304225316063320049839438306583514692419363721059864872061642642271586373529228803139913538769017740679958571424154785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7457918304225316063320049839438306583514692419363721059864872061642642271586373529228803139913538769017740679958571424154785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7457918304225316063320049839438306583514692419363721059864872061642642271586373529228803139913538769017740679958571424154785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7458757980940429345952001347774451804272182943939120593769433180656927844344158541405298605956967609485769239369734718264972 : Int) * 7457918304225316063320049839438306583514692419363721059864872061642642271586373529228803139913538769017740679958571424154785 = (7458757980940429345952001347774451804272182943939120593769433180656927844344158541405298605956967609485769239369734718264972 : Int) * 7457918304225316063320049839438306583514692419363721059864872061642642271586373529228803139913538769017740679958571424154785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G026082P06LogY ^ 2) * q11EdgeS003G026082P06LogH1)) = q11EdgeS003G026082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P06LogY ^ 2) 0 5 q11EdgeS003G026082P06LogH1 q11EdgeS003G026082P06LogH0 q11EdgeS003G026082P06LogH1_exact hBridge32
theorem q11EdgeS003G026082P06LogP0_exact : (q11EdgeS003G026082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G026082P06LogP0 := by
  have hBridge1 : q11EdgeS003G026082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G026082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G026082P06LogP1_exact : (q11EdgeS003G026082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G026082P06LogP1 := by
  have hBridge1 : q11EdgeS003G026082P06LogP1 = N3.frac (393650322178885134841) (1165689478491396496534009) := rfl
  have hBridge2 : q11EdgeS003G026082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G026082P06LogY = N3.frac (-19840623029) (1079671004747) := rfl
  have hInt4 : (1079671004747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1079671004747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1165689478491396496534009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19840623029 : Int) * (-19840623029 : Int) * (1165689478491396496534009 : Int) = (393650322178885134841 : Int) * 1079671004747 * 1079671004747 := rfl
  have hBridge8 : (q11EdgeS003G026082P06LogY * q11EdgeS003G026082P06LogY) = N3.frac (393650322178885134841) (1165689478491396496534009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P06LogY ^ 2) = (q11EdgeS003G026082P06LogY * q11EdgeS003G026082P06LogY) := pow_two q11EdgeS003G026082P06LogY
  have hBridge10 : (q11EdgeS003G026082P06LogY ^ 2) = N3.frac (393650322178885134841) (1165689478491396496534009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1165689478491396496534009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1165689478491396496534009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (393650322178885134841 : Int) * (1165689478491396496534009 : Int) = (393650322178885134841 : Int) * 1 * 1165689478491396496534009 := rfl
  have hBridge15 : (q11EdgeS003G026082P06LogP0 * (q11EdgeS003G026082P06LogY ^ 2)) = N3.frac (393650322178885134841) (1165689478491396496534009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1165689478491396496534009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1165689478491396496534009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (393650322178885134841 : Int) * 1165689478491396496534009 = (393650322178885134841 : Int) * 1165689478491396496534009 := rfl
  have hBridge19 : (q11EdgeS003G026082P06LogP0 * (q11EdgeS003G026082P06LogY ^ 2)) = q11EdgeS003G026082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P06LogY ^ 2) 0 q11EdgeS003G026082P06LogP0 q11EdgeS003G026082P06LogP1 q11EdgeS003G026082P06LogP0_exact hBridge19
theorem q11EdgeS003G026082P06LogP2_exact : (q11EdgeS003G026082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G026082P06LogP2 := by
  have hBridge1 : q11EdgeS003G026082P06LogP2 = N3.frac (154960576151540065894346029071082752095281) (1358831960265543935312986037720502319150093612081) := rfl
  have hBridge2 : q11EdgeS003G026082P06LogP1 = N3.frac (393650322178885134841) (1165689478491396496534009) := rfl
  have hBridge3 : q11EdgeS003G026082P06LogY = N3.frac (-19840623029) (1079671004747) := rfl
  have hInt4 : (1079671004747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1079671004747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1165689478491396496534009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19840623029 : Int) * (-19840623029 : Int) * (1165689478491396496534009 : Int) = (393650322178885134841 : Int) * 1079671004747 * 1079671004747 := rfl
  have hBridge8 : (q11EdgeS003G026082P06LogY * q11EdgeS003G026082P06LogY) = N3.frac (393650322178885134841) (1165689478491396496534009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P06LogY ^ 2) = (q11EdgeS003G026082P06LogY * q11EdgeS003G026082P06LogY) := pow_two q11EdgeS003G026082P06LogY
  have hBridge10 : (q11EdgeS003G026082P06LogY ^ 2) = N3.frac (393650322178885134841) (1165689478491396496534009) := hBridge9.trans hBridge8
  have hInt11 : (1165689478491396496534009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1165689478491396496534009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1358831960265543935312986037720502319150093612081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (393650322178885134841 : Int) * (393650322178885134841 : Int) * (1358831960265543935312986037720502319150093612081 : Int) = (154960576151540065894346029071082752095281 : Int) * 1165689478491396496534009 * 1165689478491396496534009 := rfl
  have hBridge15 : (q11EdgeS003G026082P06LogP1 * (q11EdgeS003G026082P06LogY ^ 2)) = N3.frac (154960576151540065894346029071082752095281) (1358831960265543935312986037720502319150093612081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1358831960265543935312986037720502319150093612081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1358831960265543935312986037720502319150093612081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (154960576151540065894346029071082752095281 : Int) * 1358831960265543935312986037720502319150093612081 = (154960576151540065894346029071082752095281 : Int) * 1358831960265543935312986037720502319150093612081 := rfl
  have hBridge19 : (q11EdgeS003G026082P06LogP1 * (q11EdgeS003G026082P06LogY ^ 2)) = q11EdgeS003G026082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P06LogY ^ 2) 1 q11EdgeS003G026082P06LogP1 q11EdgeS003G026082P06LogP2 q11EdgeS003G026082P06LogP1_exact hBridge19
theorem q11EdgeS003G026082P06LogP3_exact : (q11EdgeS003G026082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G026082P06LogP3 := by
  have hBridge1 : q11EdgeS003G026082P06LogP3 = N3.frac (61000280727079411295117825860577200920847084412915716964785321) (1583976119119383915993988476547995511893193054325152805713609007869762729) := rfl
  have hBridge2 : q11EdgeS003G026082P06LogP2 = N3.frac (154960576151540065894346029071082752095281) (1358831960265543935312986037720502319150093612081) := rfl
  have hBridge3 : q11EdgeS003G026082P06LogY = N3.frac (-19840623029) (1079671004747) := rfl
  have hInt4 : (1079671004747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1079671004747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1165689478491396496534009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19840623029 : Int) * (-19840623029 : Int) * (1165689478491396496534009 : Int) = (393650322178885134841 : Int) * 1079671004747 * 1079671004747 := rfl
  have hBridge8 : (q11EdgeS003G026082P06LogY * q11EdgeS003G026082P06LogY) = N3.frac (393650322178885134841) (1165689478491396496534009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P06LogY ^ 2) = (q11EdgeS003G026082P06LogY * q11EdgeS003G026082P06LogY) := pow_two q11EdgeS003G026082P06LogY
  have hBridge10 : (q11EdgeS003G026082P06LogY ^ 2) = N3.frac (393650322178885134841) (1165689478491396496534009) := hBridge9.trans hBridge8
  have hInt11 : (1358831960265543935312986037720502319150093612081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1165689478491396496534009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1583976119119383915993988476547995511893193054325152805713609007869762729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (154960576151540065894346029071082752095281 : Int) * (393650322178885134841 : Int) * (1583976119119383915993988476547995511893193054325152805713609007869762729 : Int) = (61000280727079411295117825860577200920847084412915716964785321 : Int) * 1358831960265543935312986037720502319150093612081 * 1165689478491396496534009 := rfl
  have hBridge15 : (q11EdgeS003G026082P06LogP2 * (q11EdgeS003G026082P06LogY ^ 2)) = N3.frac (61000280727079411295117825860577200920847084412915716964785321) (1583976119119383915993988476547995511893193054325152805713609007869762729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1583976119119383915993988476547995511893193054325152805713609007869762729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1583976119119383915993988476547995511893193054325152805713609007869762729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61000280727079411295117825860577200920847084412915716964785321 : Int) * 1583976119119383915993988476547995511893193054325152805713609007869762729 = (61000280727079411295117825860577200920847084412915716964785321 : Int) * 1583976119119383915993988476547995511893193054325152805713609007869762729 := rfl
  have hBridge19 : (q11EdgeS003G026082P06LogP2 * (q11EdgeS003G026082P06LogY ^ 2)) = q11EdgeS003G026082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P06LogY ^ 2) 2 q11EdgeS003G026082P06LogP2 q11EdgeS003G026082P06LogP3 q11EdgeS003G026082P06LogP2_exact hBridge19
theorem q11EdgeS003G026082P06LogP4_exact : (q11EdgeS003G026082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G026082P06LogP4 := by
  have hBridge1 : q11EdgeS003G026082P06LogP4 = N3.frac (24012780161217247819096023187598192972402260744721533005194741623737175395702468961) (1846424296239100772245429643758275510241215965990472944820022165019158378159421924065521709150561) := rfl
  have hBridge2 : q11EdgeS003G026082P06LogP3 = N3.frac (61000280727079411295117825860577200920847084412915716964785321) (1583976119119383915993988476547995511893193054325152805713609007869762729) := rfl
  have hBridge3 : q11EdgeS003G026082P06LogY = N3.frac (-19840623029) (1079671004747) := rfl
  have hInt4 : (1079671004747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1079671004747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1165689478491396496534009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19840623029 : Int) * (-19840623029 : Int) * (1165689478491396496534009 : Int) = (393650322178885134841 : Int) * 1079671004747 * 1079671004747 := rfl
  have hBridge8 : (q11EdgeS003G026082P06LogY * q11EdgeS003G026082P06LogY) = N3.frac (393650322178885134841) (1165689478491396496534009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P06LogY ^ 2) = (q11EdgeS003G026082P06LogY * q11EdgeS003G026082P06LogY) := pow_two q11EdgeS003G026082P06LogY
  have hBridge10 : (q11EdgeS003G026082P06LogY ^ 2) = N3.frac (393650322178885134841) (1165689478491396496534009) := hBridge9.trans hBridge8
  have hInt11 : (1583976119119383915993988476547995511893193054325152805713609007869762729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1165689478491396496534009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1846424296239100772245429643758275510241215965990472944820022165019158378159421924065521709150561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61000280727079411295117825860577200920847084412915716964785321 : Int) * (393650322178885134841 : Int) * (1846424296239100772245429643758275510241215965990472944820022165019158378159421924065521709150561 : Int) = (24012780161217247819096023187598192972402260744721533005194741623737175395702468961 : Int) * 1583976119119383915993988476547995511893193054325152805713609007869762729 * 1165689478491396496534009 := rfl
  have hBridge15 : (q11EdgeS003G026082P06LogP3 * (q11EdgeS003G026082P06LogY ^ 2)) = N3.frac (24012780161217247819096023187598192972402260744721533005194741623737175395702468961) (1846424296239100772245429643758275510241215965990472944820022165019158378159421924065521709150561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1846424296239100772245429643758275510241215965990472944820022165019158378159421924065521709150561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1846424296239100772245429643758275510241215965990472944820022165019158378159421924065521709150561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24012780161217247819096023187598192972402260744721533005194741623737175395702468961 : Int) * 1846424296239100772245429643758275510241215965990472944820022165019158378159421924065521709150561 = (24012780161217247819096023187598192972402260744721533005194741623737175395702468961 : Int) * 1846424296239100772245429643758275510241215965990472944820022165019158378159421924065521709150561 := rfl
  have hBridge19 : (q11EdgeS003G026082P06LogP3 * (q11EdgeS003G026082P06LogY ^ 2)) = q11EdgeS003G026082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P06LogY ^ 2) 3 q11EdgeS003G026082P06LogP3 q11EdgeS003G026082P06LogP4 q11EdgeS003G026082P06LogP3_exact hBridge19
theorem q11EdgeS003G026082P06LogP5_exact : (q11EdgeS003G026082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G026082P06LogP5 := by
  have hBridge1 : q11EdgeS003G026082P06LogP5 = N3.frac (9452638646873910932987584371531400352844652444483708272841290223521435246715134229697359134005102170201) (2152357374956801172675339059000954280956621188849558747435749512739579299159126559661992248171295460033979994216037929049) := rfl
  have hBridge2 : q11EdgeS003G026082P06LogP4 = N3.frac (24012780161217247819096023187598192972402260744721533005194741623737175395702468961) (1846424296239100772245429643758275510241215965990472944820022165019158378159421924065521709150561) := rfl
  have hBridge3 : q11EdgeS003G026082P06LogY = N3.frac (-19840623029) (1079671004747) := rfl
  have hInt4 : (1079671004747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1079671004747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1165689478491396496534009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19840623029 : Int) * (-19840623029 : Int) * (1165689478491396496534009 : Int) = (393650322178885134841 : Int) * 1079671004747 * 1079671004747 := rfl
  have hBridge8 : (q11EdgeS003G026082P06LogY * q11EdgeS003G026082P06LogY) = N3.frac (393650322178885134841) (1165689478491396496534009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P06LogY ^ 2) = (q11EdgeS003G026082P06LogY * q11EdgeS003G026082P06LogY) := pow_two q11EdgeS003G026082P06LogY
  have hBridge10 : (q11EdgeS003G026082P06LogY ^ 2) = N3.frac (393650322178885134841) (1165689478491396496534009) := hBridge9.trans hBridge8
  have hInt11 : (1846424296239100772245429643758275510241215965990472944820022165019158378159421924065521709150561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1165689478491396496534009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2152357374956801172675339059000954280956621188849558747435749512739579299159126559661992248171295460033979994216037929049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24012780161217247819096023187598192972402260744721533005194741623737175395702468961 : Int) * (393650322178885134841 : Int) * (2152357374956801172675339059000954280956621188849558747435749512739579299159126559661992248171295460033979994216037929049 : Int) = (9452638646873910932987584371531400352844652444483708272841290223521435246715134229697359134005102170201 : Int) * 1846424296239100772245429643758275510241215965990472944820022165019158378159421924065521709150561 * 1165689478491396496534009 := rfl
  have hBridge15 : (q11EdgeS003G026082P06LogP4 * (q11EdgeS003G026082P06LogY ^ 2)) = N3.frac (9452638646873910932987584371531400352844652444483708272841290223521435246715134229697359134005102170201) (2152357374956801172675339059000954280956621188849558747435749512739579299159126559661992248171295460033979994216037929049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2152357374956801172675339059000954280956621188849558747435749512739579299159126559661992248171295460033979994216037929049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2152357374956801172675339059000954280956621188849558747435749512739579299159126559661992248171295460033979994216037929049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9452638646873910932987584371531400352844652444483708272841290223521435246715134229697359134005102170201 : Int) * 2152357374956801172675339059000954280956621188849558747435749512739579299159126559661992248171295460033979994216037929049 = (9452638646873910932987584371531400352844652444483708272841290223521435246715134229697359134005102170201 : Int) * 2152357374956801172675339059000954280956621188849558747435749512739579299159126559661992248171295460033979994216037929049 := rfl
  have hBridge19 : (q11EdgeS003G026082P06LogP4 * (q11EdgeS003G026082P06LogY ^ 2)) = q11EdgeS003G026082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P06LogY ^ 2) 4 q11EdgeS003G026082P06LogP4 q11EdgeS003G026082P06LogP5 q11EdgeS003G026082P06LogP4_exact hBridge19
theorem q11EdgeS003G026082P06LogP6_exact : (q11EdgeS003G026082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G026082P06LogP6 := by
  have hBridge1 : q11EdgeS003G026082P06LogP6 = N3.frac (3721034248782495871119170350228011527288469844533269515815286172399586378598609005756074274645576374250628144820387617073041) (2508980345940504704868612308224492593894380424150105331648104452116594856029761867937804140013947809519857817015247400150476774491087410757527441) := rfl
  have hBridge2 : q11EdgeS003G026082P06LogP5 = N3.frac (9452638646873910932987584371531400352844652444483708272841290223521435246715134229697359134005102170201) (2152357374956801172675339059000954280956621188849558747435749512739579299159126559661992248171295460033979994216037929049) := rfl
  have hBridge3 : q11EdgeS003G026082P06LogY = N3.frac (-19840623029) (1079671004747) := rfl
  have hInt4 : (1079671004747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1079671004747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1165689478491396496534009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19840623029 : Int) * (-19840623029 : Int) * (1165689478491396496534009 : Int) = (393650322178885134841 : Int) * 1079671004747 * 1079671004747 := rfl
  have hBridge8 : (q11EdgeS003G026082P06LogY * q11EdgeS003G026082P06LogY) = N3.frac (393650322178885134841) (1165689478491396496534009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P06LogY ^ 2) = (q11EdgeS003G026082P06LogY * q11EdgeS003G026082P06LogY) := pow_two q11EdgeS003G026082P06LogY
  have hBridge10 : (q11EdgeS003G026082P06LogY ^ 2) = N3.frac (393650322178885134841) (1165689478491396496534009) := hBridge9.trans hBridge8
  have hInt11 : (2152357374956801172675339059000954280956621188849558747435749512739579299159126559661992248171295460033979994216037929049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1165689478491396496534009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2508980345940504704868612308224492593894380424150105331648104452116594856029761867937804140013947809519857817015247400150476774491087410757527441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9452638646873910932987584371531400352844652444483708272841290223521435246715134229697359134005102170201 : Int) * (393650322178885134841 : Int) * (2508980345940504704868612308224492593894380424150105331648104452116594856029761867937804140013947809519857817015247400150476774491087410757527441 : Int) = (3721034248782495871119170350228011527288469844533269515815286172399586378598609005756074274645576374250628144820387617073041 : Int) * 2152357374956801172675339059000954280956621188849558747435749512739579299159126559661992248171295460033979994216037929049 * 1165689478491396496534009 := rfl
  have hBridge15 : (q11EdgeS003G026082P06LogP5 * (q11EdgeS003G026082P06LogY ^ 2)) = N3.frac (3721034248782495871119170350228011527288469844533269515815286172399586378598609005756074274645576374250628144820387617073041) (2508980345940504704868612308224492593894380424150105331648104452116594856029761867937804140013947809519857817015247400150476774491087410757527441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2508980345940504704868612308224492593894380424150105331648104452116594856029761867937804140013947809519857817015247400150476774491087410757527441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2508980345940504704868612308224492593894380424150105331648104452116594856029761867937804140013947809519857817015247400150476774491087410757527441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3721034248782495871119170350228011527288469844533269515815286172399586378598609005756074274645576374250628144820387617073041 : Int) * 2508980345940504704868612308224492593894380424150105331648104452116594856029761867937804140013947809519857817015247400150476774491087410757527441 = (3721034248782495871119170350228011527288469844533269515815286172399586378598609005756074274645576374250628144820387617073041 : Int) * 2508980345940504704868612308224492593894380424150105331648104452116594856029761867937804140013947809519857817015247400150476774491087410757527441 := rfl
  have hBridge19 : (q11EdgeS003G026082P06LogP5 * (q11EdgeS003G026082P06LogY ^ 2)) = q11EdgeS003G026082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P06LogY ^ 2) 5 q11EdgeS003G026082P06LogP5 q11EdgeS003G026082P06LogP6 q11EdgeS003G026082P06LogP5_exact hBridge19
def q11EdgeS003G026082P06LogPositive : QI := ⟨((360854192379 : Rat) / 549755813888), ((90213548095 : Rat) / 137438953472)⟩
theorem q11EdgeS003G026082P06LogPositive_exact : logPos q11EdgeS003G026082P06LogArgument q11EdgeS003G026082P06LogK = q11EdgeS003G026082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G026082P06LogArgument q11EdgeS003G026082P06LogK q11EdgeS003G026082P06LogDown q11EdgeS003G026082P06LogUp q11EdgeS003G026082P06LogY q11EdgeS003G026082P06LogH0 q11EdgeS003G026082P06LogP6 q11EdgeS003G026082P06LogPositive
    q11EdgeS003G026082P06LogDown_exact q11EdgeS003G026082P06LogUp_exact q11EdgeS003G026082P06LogY_exact q11EdgeS003G026082P06LogH0_exact q11EdgeS003G026082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P06LogDown = N3.frac (529915190859) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G026082P06LogUp = N3.frac (1059830381719) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G026082P06LogY = N3.frac (-19840623029) (1079671004747) := rfl
  have hBridge7 : q11EdgeS003G026082P06LogH0 = N3.frac (7458757980940429345952001347774451804272182943939120593769433180656927844344158541405298605956967609485769239369734718264972) (7457918304225316063320049839438306583514692419363721059864872061642642271586373529228803139913538769017740679958571424154785) := rfl
  have hBridge8 : q11EdgeS003G026082P06LogP6 = N3.frac (3721034248782495871119170350228011527288469844533269515815286172399586378598609005756074274645576374250628144820387617073041) (2508980345940504704868612308224492593894380424150105331648104452116594856029761867937804140013947809519857817015247400150476774491087410757527441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (529915190859 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 529915190858 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G026082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1079671004747 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1079671004746 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-19840623029 : Int) * 1 < (0 : Int) * 1079671004747 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19840623028 rfl
  have hBridge16 : q11EdgeS003G026082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G026082P06LogY) = N3.frac (19840623029) (1079671004747) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-19840623029) (1079671004747))
  have hInt18 : (1079671004747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7457918304225316063320049839438306583514692419363721059864872061642642271586373529228803139913538769017740679958571424154785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8052098148843989409558396882776472495143532831051092995144950154844320900623554357896506258122718821453721634198765775851959426197764395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-19840623029 : Int) * (7458757980940429345952001347774451804272182943939120593769433180656927844344158541405298605956967609485769239369734718264972 : Int) * (8052098148843989409558396882776472495143532831051092995144950154844320900623554357896506258122718821453721634198765775851959426197764395 : Int) = (-147986405364384225558442685869292826365693273501619532026749969880418559936886039358233017543971408135770432018418972096828830387240188 : Int) * 1079671004747 * 7457918304225316063320049839438306583514692419363721059864872061642642271586373529228803139913538769017740679958571424154785 := rfl
  have hBridge22 : (q11EdgeS003G026082P06LogY * q11EdgeS003G026082P06LogH0) = N3.frac (-147986405364384225558442685869292826365693273501619532026749969880418559936886039358233017543971408135770432018418972096828830387240188) (8052098148843989409558396882776472495143532831051092995144950154844320900623554357896506258122718821453721634198765775851959426197764395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8052098148843989409558396882776472495143532831051092995144950154844320900623554357896506258122718821453721634198765775851959426197764395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8052098148843989409558396882776472495143532831051092995144950154844320900623554357896506258122718821453721634198765775851959426197764395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-147986405364384225558442685869292826365693273501619532026749969880418559936886039358233017543971408135770432018418972096828830387240188 : Int) * (8052098148843989409558396882776472495143532831051092995144950154844320900623554357896506258122718821453721634198765775851959426197764395 : Int) = (-295972810728768451116885371738585652731386547003239064053499939760837119873772078716466035087942816271540864036837944193657660774480376 : Int) * 1 * 8052098148843989409558396882776472495143532831051092995144950154844320900623554357896506258122718821453721634198765775851959426197764395 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G026082P06LogY * q11EdgeS003G026082P06LogH0)) = N3.frac (-295972810728768451116885371738585652731386547003239064053499939760837119873772078716466035087942816271540864036837944193657660774480376) (8052098148843989409558396882776472495143532831051092995144950154844320900623554357896506258122718821453721634198765775851959426197764395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1079671004747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2508980345940504704868612308224492593894380424150105331648104452116594856029761867937804140013947809519857817015247400150476774491087410757527441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2708873330992060357389775353444348770484205950139192246966390591254727919001984807291556520753755298098324660945434233139244818105880084369182348617893762427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19840623029 : Int) * (3721034248782495871119170350228011527288469844533269515815286172399586378598609005756074274645576374250628144820387617073041 : Int) * (2708873330992060357389775353444348770484205950139192246966390591254727919001984807291556520753755298098324660945434233139244818105880084369182348617893762427 : Int) = (73827637808091702792624427254107880909197076723618836912148446542336497693298274586970760810167493423935335387838929624005810839661189 : Int) * 1079671004747 * 2508980345940504704868612308224492593894380424150105331648104452116594856029761867937804140013947809519857817015247400150476774491087410757527441 := rfl
  have hBridge32 : ((-q11EdgeS003G026082P06LogY) * q11EdgeS003G026082P06LogP6) = N3.frac (73827637808091702792624427254107880909197076723618836912148446542336497693298274586970760810167493423935335387838929624005810839661189) (2708873330992060357389775353444348770484205950139192246966390591254727919001984807291556520753755298098324660945434233139244818105880084369182348617893762427) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1079671004747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1079671004747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1165689478491396496534009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-19840623029 : Int) * (-19840623029 : Int) * (1165689478491396496534009 : Int) = (393650322178885134841 : Int) * 1079671004747 * 1079671004747 := rfl
  have hBridge37 : (q11EdgeS003G026082P06LogY * q11EdgeS003G026082P06LogY) = N3.frac (393650322178885134841) (1165689478491396496534009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G026082P06LogY ^ 2) = (q11EdgeS003G026082P06LogY * q11EdgeS003G026082P06LogY) := pow_two q11EdgeS003G026082P06LogY
  have hBridge39 : (q11EdgeS003G026082P06LogY ^ 2) = N3.frac (393650322178885134841) (1165689478491396496534009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1165689478491396496534009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1165689478491396496534009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1165689478491396496534009 - (393650322178885134841 : Int) * 1) * (1165689478491396496534009 : Int) = (1165295828169217611399168 : Int) * 1 * 1165689478491396496534009 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G026082P06LogY ^ 2)) = N3.frac (1165295828169217611399168) (1165689478491396496534009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2708873330992060357389775353444348770484205950139192246966390591254727919001984807291556520753755298098324660945434233139244818105880084369182348617893762427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1165689478491396496534009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2707958551473876103126587423763393508015987578281207567906037794917837485596734780640058228686373470371142034412302346282724867530046682079606206262415458304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1165295828169217611399168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (73827637808091702792624427254107880909197076723618836912148446542336497693298274586970760810167493423935335387838929624005810839661189 : Int) * 1165689478491396496534009 * (2707958551473876103126587423763393508015987578281207567906037794917837485596734780640058228686373470371142034412302346282724867530046682079606206262415458304 : Int) = (73827637808091702792624427254107880909197076723618836912148446542336497693298274586970760810167493423935335387838929624005810839661189 : Int) * 2708873330992060357389775353444348770484205950139192246966390591254727919001984807291556520753755298098324660945434233139244818105880084369182348617893762427 * (1165295828169217611399168 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G026082P06LogY) * q11EdgeS003G026082P06LogP6) / ((1 : Rat) - (q11EdgeS003G026082P06LogY ^ 2))) = N3.frac (73827637808091702792624427254107880909197076723618836912148446542336497693298274586970760810167493423935335387838929624005810839661189) (2707958551473876103126587423763393508015987578281207567906037794917837485596734780640058228686373470371142034412302346282724867530046682079606206262415458304) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2707958551473876103126587423763393508015987578281207567906037794917837485596734780640058228686373470371142034412302346282724867530046682079606206262415458304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1353979275736938051563293711881696754007993789140603783953018897458918742798367390320029114343186735185571017206151173141362433765023341039803103131207729152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (73827637808091702792624427254107880909197076723618836912148446542336497693298274586970760810167493423935335387838929624005810839661189 : Int) * (1353979275736938051563293711881696754007993789140603783953018897458918742798367390320029114343186735185571017206151173141362433765023341039803103131207729152 : Int) = (73827637808091702792624427254107880909197076723618836912148446542336497693298274586970760810167493423935335387838929624005810839661189 : Int) * 1 * 2707958551473876103126587423763393508015987578281207567906037794917837485596734780640058228686373470371142034412302346282724867530046682079606206262415458304 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G026082P06LogY) * q11EdgeS003G026082P06LogP6) / ((1 : Rat) - (q11EdgeS003G026082P06LogY ^ 2)))) = N3.frac (73827637808091702792624427254107880909197076723618836912148446542336497693298274586970760810167493423935335387838929624005810839661189) (1353979275736938051563293711881696754007993789140603783953018897458918742798367390320029114343186735185571017206151173141362433765023341039803103131207729152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G026082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G026082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G026082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G026082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1059830381719 : Int) * 549755813888 - (529915190859 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G026082P06LogUp - q11EdgeS003G026082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1059830381718 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (529915190859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1059830381718 : Int) = (1 : Int) * 1099511627776 * (529915190859 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G026082P06LogUp - q11EdgeS003G026082P06LogDown) / q11EdgeS003G026082P06LogDown) = N3.frac (1) (1059830381718) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (8052098148843989409558396882776472495143532831051092995144950154844320900623554357896506258122718821453721634198765775851959426197764395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1353979275736938051563293711881696754007993789140603783953018897458918742798367390320029114343186735185571017206151173141362433765023341039803103131207729152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (173760673719573716617289359691484416764359202939710818940637425173894571992457148424403736340708964348814947208122733886474845666511328766774731568504991907840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-295972810728768451116885371738585652731386547003239064053499939760837119873772078716466035087942816271540864036837944193657660774480376 : Int) * 1353979275736938051563293711881696754007993789140603783953018897458918742798367390320029114343186735185571017206151173141362433765023341039803103131207729152 - (73827637808091702792624427254107880909197076723618836912148446542336497693298274586970760810167493423935335387838929624005810839661189 : Int) * 8052098148843989409558396882776472495143532831051092995144950154844320900623554357896506258122718821453721634198765775851959426197764395) * (173760673719573716617289359691484416764359202939710818940637425173894571992457148424403736340708964348814947208122733886474845666511328766774731568504991907840 : Int) = (-6386960770254654217327043162117846531680920664801851212477378022563845533913405767135889290840261405259314146928203440686331936322917667017881637004599458647 : Int) * 8052098148843989409558396882776472495143532831051092995144950154844320900623554357896506258122718821453721634198765775851959426197764395 * 1353979275736938051563293711881696754007993789140603783953018897458918742798367390320029114343186735185571017206151173141362433765023341039803103131207729152 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G026082P06LogY * q11EdgeS003G026082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G026082P06LogY) * q11EdgeS003G026082P06LogP6) / ((1 : Rat) - (q11EdgeS003G026082P06LogY ^ 2))))) = N3.frac (-6386960770254654217327043162117846531680920664801851212477378022563845533913405767135889290840261405259314146928203440686331936322917667017881637004599458647) (173760673719573716617289359691484416764359202939710818940637425173894571992457148424403736340708964348814947208122733886474845666511328766774731568504991907840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G026082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (173760673719573716617289359691484416764359202939710818940637425173894571992457148424403736340708964348814947208122733886474845666511328766774731568504991907840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (16571109172780391370514808625362817455707474035235483068526976125134904097791399805488942750998398241883749695598863018653378073359616161992524296617984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6386960770254654217327043162117846531680920664801851212477378022563845533913405767135889290840261405259314146928203440686331936322917667017881637004599458647 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 173760673719573716617289359691484416764359202939710818940637425173894571992457148424403736340708964348814947208122733886474845666511328766774731568504991907840) * (16571109172780391370514808625362817455707474035235483068526976125134904097791399805488942750998398241883749695598863018653378073359616161992524296617984000000000000000000000 : Int) = (10877109557215161558959894255890752033877318836694651491119757761707293877999480159696026220302764951026103136794447915872664642346261855492297060604963550134540683474020953 : Int) * 173760673719573716617289359691484416764359202939710818940637425173894571992457148424403736340708964348814947208122733886474845666511328766774731568504991907840 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G026082P06LogY * q11EdgeS003G026082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G026082P06LogY) * q11EdgeS003G026082P06LogP6) / ((1 : Rat) - (q11EdgeS003G026082P06LogY ^ 2))))) + ((q11EdgeS003G026082P06LogK : Rat) * L2.lo)) = N3.frac (10877109557215161558959894255890752033877318836694651491119757761707293877999480159696026220302764951026103136794447915872664642346261855492297060604963550134540683474020953) (16571109172780391370514808625362817455707474035235483068526976125134904097791399805488942750998398241883749695598863018653378073359616161992524296617984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (8052098148843989409558396882776472495143532831051092995144950154844320900623554357896506258122718821453721634198765775851959426197764395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1353979275736938051563293711881696754007993789140603783953018897458918742798367390320029114343186735185571017206151173141362433765023341039803103131207729152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (521282021158721149851868079074453250293077608819132456821912275521683715977371445273211209022126893046444841624368201659424536999533986300324194705514975723520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-295972810728768451116885371738585652731386547003239064053499939760837119873772078716466035087942816271540864036837944193657660774480376 : Int) * 1353979275736938051563293711881696754007993789140603783953018897458918742798367390320029114343186735185571017206151173141362433765023341039803103131207729152 + (73827637808091702792624427254107880909197076723618836912148446542336497693298274586970760810167493423935335387838929624005810839661189 : Int) * 8052098148843989409558396882776472495143532831051092995144950154844320900623554357896506258122718821453721634198765775851959426197764395) * (521282021158721149851868079074453250293077608819132456821912275521683715977371445273211209022126893046444841624368201659424536999533986300324194705514975723520 : Int) = (-19160882310763962651924282205241308983892441185419890569132052318614350097317862997570068769296944544345974954960781352122565600720117025243160436667259260411 : Int) * 8052098148843989409558396882776472495143532831051092995144950154844320900623554357896506258122718821453721634198765775851959426197764395 * 1353979275736938051563293711881696754007993789140603783953018897458918742798367390320029114343186735185571017206151173141362433765023341039803103131207729152 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G026082P06LogY * q11EdgeS003G026082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082P06LogY) * q11EdgeS003G026082P06LogP6) / ((1 : Rat) - (q11EdgeS003G026082P06LogY ^ 2))))) = N3.frac (-19160882310763962651924282205241308983892441185419890569132052318614350097317862997570068769296944544345974954960781352122565600720117025243160436667259260411) (521282021158721149851868079074453250293077608819132456821912275521683715977371445273211209022126893046444841624368201659424536999533986300324194705514975723520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (521282021158721149851868079074453250293077608819132456821912275521683715977371445273211209022126893046444841624368201659424536999533986300324194705514975723520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1059830381718 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (521282021158721149851868079074453250293077608819132456821912275521683715977371445273211209022126893046444841624368201659424536999533986300324194705514975723520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-19160882310763962651924282205241308983892441185419890569132052318614350097317862997570068769296944544345974954960781352122565600720117025243160436667259260411 : Int) * 1059830381718 + (1 : Int) * 521282021158721149851868079074453250293077608819132456821912275521683715977371445273211209022126893046444841624368201659424536999533986300324194705514975723520) * (521282021158721149851868079074453250293077608819132456821912275521683715977371445273211209022126893046444841624368201659424536999533986300324194705514975723520 : Int) = (-19160882310272108455110528253664794645564074322559304011474925382163473685661237301719296403438188651278648210886151697418617168068053277359948721754004491771 : Int) * 521282021158721149851868079074453250293077608819132456821912275521683715977371445273211209022126893046444841624368201659424536999533986300324194705514975723520 * 1059830381718 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G026082P06LogY * q11EdgeS003G026082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082P06LogY) * q11EdgeS003G026082P06LogP6) / ((1 : Rat) - (q11EdgeS003G026082P06LogY ^ 2))))) + ((q11EdgeS003G026082P06LogUp - q11EdgeS003G026082P06LogDown) / q11EdgeS003G026082P06LogDown)) = N3.frac (-19160882310272108455110528253664794645564074322559304011474925382163473685661237301719296403438188651278648210886151697418617168068053277359948721754004491771) (521282021158721149851868079074453250293077608819132456821912275521683715977371445273211209022126893046444841624368201659424536999533986300324194705514975723520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G026082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (521282021158721149851868079074453250293077608819132456821912275521683715977371445273211209022126893046444841624368201659424536999533986300324194705514975723520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (49713327518341174111544425876088452367122422105706449205580928375404712293374199416466828252995194725651249086796589055960134220078848485977572889853952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-19160882310272108455110528253664794645564074322559304011474925382163473685661237301719296403438188651278648210886151697418617168068053277359948721754004491771 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 521282021158721149851868079074453250293077608819132456821912275521683715977371445273211209022126893046444841624368201659424536999533986300324194705514975723520) * (49713327518341174111544425876088452367122422105706449205580928375404712293374199416466828252995194725651249086796589055960134220078848485977572889853952000000000000000000000 : Int) = (32631328671692391548426607669047785018880735401735175069315149282126123136083257628747240723082135090674106514162238698264091442385795981110939712990439954456959547628323061 : Int) * 521282021158721149851868079074453250293077608819132456821912275521683715977371445273211209022126893046444841624368201659424536999533986300324194705514975723520 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G026082P06LogY * q11EdgeS003G026082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082P06LogY) * q11EdgeS003G026082P06LogP6) / ((1 : Rat) - (q11EdgeS003G026082P06LogY ^ 2))))) + ((q11EdgeS003G026082P06LogUp - q11EdgeS003G026082P06LogDown) / q11EdgeS003G026082P06LogDown)) + ((q11EdgeS003G026082P06LogK : Rat) * L2.hi)) = N3.frac (32631328671692391548426607669047785018880735401735175069315149282126123136083257628747240723082135090674106514162238698264091442385795981110939712990439954456959547628323061) (49713327518341174111544425876088452367122422105706449205580928375404712293374199416466828252995194725651249086796589055960134220078848485977572889853952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (16571109172780391370514808625362817455707474035235483068526976125134904097791399805488942750998398241883749695598863018653378073359616161992524296617984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (721708384758 : Int) * 16571109172780391370514808625362817455707474035235483068526976125134904097791399805488942750998398241883749695598863018653378073359616161992524296617984000000000000000000000 ≤ (10877109557215161558959894255890752033877318836694651491119757761707293877999480159696026220302764951026103136794447915872664642346261855492297060604963550134540683474020953 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15715095289490690865187707922585236702658116919649099908455691386941556025973963591682883861083605383893416006774694844036621822577645951868281499288738688616360640960790528 rfl
  have hInt115 : (10877109557215161558959894255890752033877318836694651491119757761707293877999480159696026220302764951026103136794447915872664642346261855492297060604963550134540683474020953 : Int) * 1099511627776 < ((721708384758 : Int)+1) * 16571109172780391370514808625362817455707474035235483068526976125134904097791399805488942750998398241883749695598863018653378073359616161992524296617984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 856013883289700505327100702777580753049357115586383160071284738193348071817436213806058889914792857990333688824168174616756250781970210124242797329245311383639359039209471 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G026082P06LogY * q11EdgeS003G026082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G026082P06LogY) * q11EdgeS003G026082P06LogP6) / ((1 : Rat) - (q11EdgeS003G026082P06LogY ^ 2))))) + ((q11EdgeS003G026082P06LogK : Rat) * L2.lo))) = N3.frac (721708384758) 1099511627776 := root129_rdn_cert (721708384758 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (49713327518341174111544425876088452367122422105706449205580928375404712293374199416466828252995194725651249086796589055960134220078848485977572889853952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((721708384760 : Int)-1) * 49713327518341174111544425876088452367122422105706449205580928375404712293374199416466828252995194725651249086796589055960134220078848485977572889853952000000000000000000000 < (32631328671692391548426607669047785018880735401735175069315149282126123136083257628747240723082135090674106514162238698264091442385795981110939712990439954456959547628323061 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49006609038570035962654759148830940448594622569942870657926619318912557621613573931525820054177087738188186912925357477370293737161481235437369718641330344602089041308942335 rfl
  have hInt119 : (32631328671692391548426607669047785018880735401735175069315149282126123136083257628747240723082135090674106514162238698264091442385795981110939712990439954456959547628323061 : Int) * 1099511627776 ≤ (721708384760 : Int) * 49713327518341174111544425876088452367122422105706449205580928375404712293374199416466828252995194725651249086796589055960134220078848485977572889853952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 706718479771138148889666727257511918527799535763578547654309056492154671760625484941008198818106987463062173871231578589840482917367250540203171212621655397910958691057664 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G026082P06LogY * q11EdgeS003G026082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082P06LogY) * q11EdgeS003G026082P06LogP6) / ((1 : Rat) - (q11EdgeS003G026082P06LogY ^ 2))))) + ((q11EdgeS003G026082P06LogUp - q11EdgeS003G026082P06LogDown) / q11EdgeS003G026082P06LogDown)) + ((q11EdgeS003G026082P06LogK : Rat) * L2.hi))) = N3.frac (721708384760) 1099511627776 := root129_rup_cert (721708384760 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G026082P06LogPositive.lo = N3.frac (360854192379) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G026082P06LogPositive.hi = N3.frac (90213548095) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (721708384758 : Int) * 549755813888 = (360854192379 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G026082P06LogY * q11EdgeS003G026082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G026082P06LogY) * q11EdgeS003G026082P06LogP6) / ((1 : Rat) - (q11EdgeS003G026082P06LogY ^ 2))))) + ((q11EdgeS003G026082P06LogK : Rat) * L2.lo))) = q11EdgeS003G026082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (721708384760 : Int) * 137438953472 = (90213548095 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G026082P06LogY * q11EdgeS003G026082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082P06LogY) * q11EdgeS003G026082P06LogP6) / ((1 : Rat) - (q11EdgeS003G026082P06LogY ^ 2))))) + ((q11EdgeS003G026082P06LogUp - q11EdgeS003G026082P06LogDown) / q11EdgeS003G026082P06LogDown)) + ((q11EdgeS003G026082P06LogK : Rat) * L2.hi))) = q11EdgeS003G026082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G026082P06LogValue : QI := ⟨((360854192379 : Rat) / 549755813888), ((90213548095 : Rat) / 137438953472)⟩
theorem q11EdgeS003G026082P06LogValue_exact : logI q11EdgeS003G026082P06LogArgument = q11EdgeS003G026082P06LogValue := by
  refine q11LogI082_exact q11EdgeS003G026082P06LogArgument q11EdgeS003G026082P06LogK q11EdgeS003G026082P06LogPositive q11EdgeS003G026082P06LogValue q11EdgeS003G026082P06LogK_exact q11EdgeS003G026082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P06LogArgument = N3.frac (198533346603497926951630402574142303394081) (102983329623854696771278350610002025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (102983329623854696771278350610002025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102983329623854696771278350610002024999999 rfl
  have hInt7 : (0 : Int) * 102983329623854696771278350610002025000000 < (198533346603497926951630402574142303394081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198533346603497926951630402574142303394080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G026082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G026082P06LogPositive.lo = N3.frac (360854192379) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G026082P06LogPositive.hi = N3.frac (90213548095) (137438953472) := rfl
  have hBridge11 : q11EdgeS003G026082P06LogValue.lo = N3.frac (360854192379) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G026082P06LogValue.hi = N3.frac (90213548095) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (360854192379 : Int) * 549755813888 = (360854192379 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G026082P06LogPositive.lo = q11EdgeS003G026082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (90213548095 : Int) * 137438953472 = (90213548095 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS003G026082P06LogPositive.hi = q11EdgeS003G026082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G026082P06AtanMagnitude : Rat := ((429826636060034133009 : Rat) / 117398507387500000000)
def q11EdgeS003G026082P06AtanReduced : Rat := ((117398507387500000000 : Rat) / 429826636060034133009)
def q11EdgeS003G026082P06AtanRatio : Rat := ((39767393489965866991 : Rat) / 1836705051627636532036)
def q11EdgeS003G026082P06AtanDown : Rat := ((23806060483 : Rat) / 1099511627776)
def q11EdgeS003G026082P06AtanUp : Rat := ((5951515121 : Rat) / 274877906944)
def q11EdgeS003G026082P06AtanIndex : Nat := 1
theorem q11EdgeS003G026082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G026082P06AtanArgument = q11EdgeS003G026082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS003G026082P06AtanArgument = N3.frac (429826636060034133009) (117398507387500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt5 : (0 : Int) * 117398507387500000000 ≤ (429826636060034133009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 429826636060034133009 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G026082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G026082P06AtanMagnitude = N3.frac (429826636060034133009) (117398507387500000000) := rfl
  have hInt8 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (429826636060034133009 : Int) * 117398507387500000000 = (429826636060034133009 : Int) * 117398507387500000000 := rfl
  have hBridge11 : q11EdgeS003G026082P06AtanArgument = q11EdgeS003G026082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G026082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS003G026082P06AtanMagnitude = q11EdgeS003G026082P06AtanReduced := by
  have hBridge1 : q11EdgeS003G026082P06AtanMagnitude = N3.frac (429826636060034133009) (117398507387500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt5 : (1 : Int) * 117398507387500000000 < (429826636060034133009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312428128672534133008 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G026082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (429826636060034133009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (429826636060034133009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 117398507387500000000 * (429826636060034133009 : Int) = (117398507387500000000 : Int) * 1 * (429826636060034133009 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G026082P06AtanMagnitude) = N3.frac (117398507387500000000) (429826636060034133009) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G026082P06AtanReduced = N3.frac (117398507387500000000) (429826636060034133009) := rfl
  have hInt14 : (429826636060034133009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (429826636060034133009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (117398507387500000000 : Int) * 429826636060034133009 = (117398507387500000000 : Int) * 429826636060034133009 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G026082P06AtanMagnitude) = q11EdgeS003G026082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G026082P06AtanIndex_exact : atIdx q11EdgeS003G026082P06AtanReduced = q11EdgeS003G026082P06AtanIndex := by
  have hBridge1 : q11EdgeS003G026082P06AtanReduced = N3.frac (117398507387500000000) (429826636060034133009) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (429826636060034133009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 429826636060034133008 rfl
  have hInt12 : (1 : Int) * 429826636060034133009 ≤ (117398507387500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 509361423039965866991 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G026082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (429826636060034133009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 429826636060034133008 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (117398507387500000000 : Int) * 8 < (3 : Int) * 429826636060034133009 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 350291849080102399026 rfl
  have hBridge25 : q11EdgeS003G026082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G026082P06AtanIndex]
theorem q11EdgeS003G026082P06AtanRatio_exact : (q11EdgeS003G026082P06AtanReduced - (q11EdgeS003G026082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS003G026082P06AtanReduced * ((q11EdgeS003G026082P06AtanIndex : Rat) / 4)) = q11EdgeS003G026082P06AtanRatio := by
  have hBridge1 : q11EdgeS003G026082P06AtanReduced = N3.frac (117398507387500000000) (429826636060034133009) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G026082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G026082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G026082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G026082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (429826636060034133009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1719306544240136532036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((117398507387500000000 : Int) * 4 - (1 : Int) * 429826636060034133009) * (1719306544240136532036 : Int) = (39767393489965866991 : Int) * 429826636060034133009 * 4 := rfl
  have hBridge16 : (q11EdgeS003G026082P06AtanReduced - ((q11EdgeS003G026082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (39767393489965866991) (1719306544240136532036) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (429826636060034133009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (429826636060034133009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (117398507387500000000 : Int) * (1 : Int) * (429826636060034133009 : Int) = (29349626846875000000 : Int) * 429826636060034133009 * 4 := rfl
  have hBridge22 : (q11EdgeS003G026082P06AtanReduced * ((q11EdgeS003G026082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (29349626846875000000) (429826636060034133009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (429826636060034133009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (429826636060034133009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 429826636060034133009 + (29349626846875000000 : Int) * 1) * (429826636060034133009 : Int) = (459176262906909133009 : Int) * 1 * 429826636060034133009 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G026082P06AtanReduced * ((q11EdgeS003G026082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (459176262906909133009) (429826636060034133009) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1719306544240136532036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (429826636060034133009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1836705051627636532036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (459176262906909133009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (39767393489965866991 : Int) * 429826636060034133009 * (1836705051627636532036 : Int) = (39767393489965866991 : Int) * 1719306544240136532036 * (459176262906909133009 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G026082P06AtanReduced - ((q11EdgeS003G026082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G026082P06AtanReduced * ((q11EdgeS003G026082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (39767393489965866991) (1836705051627636532036) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G026082P06AtanRatio = N3.frac (39767393489965866991) (1836705051627636532036) := rfl
  have hInt35 : (1836705051627636532036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1836705051627636532036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (39767393489965866991 : Int) * 1836705051627636532036 = (39767393489965866991 : Int) * 1836705051627636532036 := rfl
  have hBridge38 : ((q11EdgeS003G026082P06AtanReduced - ((q11EdgeS003G026082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G026082P06AtanReduced * ((q11EdgeS003G026082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G026082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G026082P06AtanDown_exact : rdn q11EdgeS003G026082P06AtanRatio = q11EdgeS003G026082P06AtanDown := by
  have hBridge1 : q11EdgeS003G026082P06AtanRatio = N3.frac (39767393489965866991) (1836705051627636532036) := rfl
  have hInt2 : 0 < (1836705051627636532036 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (23806060483 : Int) * 1836705051627636532036 ≤ (39767393489965866991 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81923061964134008628 rfl
  have hInt4 : (39767393489965866991 : Int) * 1099511627776 < ((23806060483 : Int)+1) * 1836705051627636532036 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1754781989663502523407 rfl
  have hBridge5 : (rdn q11EdgeS003G026082P06AtanRatio) = N3.frac (23806060483) 1099511627776 := root129_rdn_cert (23806060483 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G026082P06AtanDown = N3.frac (23806060483) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23806060483 : Int) * 1099511627776 = (23806060483 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G026082P06AtanRatio) = q11EdgeS003G026082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G026082P06AtanUp_exact : rup q11EdgeS003G026082P06AtanRatio = q11EdgeS003G026082P06AtanUp := by
  have hBridge1 : q11EdgeS003G026082P06AtanRatio = N3.frac (39767393489965866991) (1836705051627636532036) := rfl
  have hInt2 : 0 < (1836705051627636532036 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((23806060484 : Int)-1) * 1836705051627636532036 < (39767393489965866991 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81923061964134008627 rfl
  have hInt4 : (39767393489965866991 : Int) * 1099511627776 ≤ (23806060484 : Int) * 1836705051627636532036 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1754781989663502523408 rfl
  have hBridge5 : (rup q11EdgeS003G026082P06AtanRatio) = N3.frac (23806060484) 1099511627776 := root129_rup_cert (23806060484 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G026082P06AtanUp = N3.frac (5951515121) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23806060484 : Int) * 274877906944 = (5951515121 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G026082P06AtanRatio) = q11EdgeS003G026082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G026082P06AtanH0 : Rat := ((8946098064601164806218988324133622249303937917314732553188780939156328069064731426159774269314327956613865137792240502372493 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G026082P06AtanH1 : Rat := ((2466371342188495028086815427987135260611937725287637567775424473132859403426096757835378511534487323 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G026082P06AtanH2 : Rat := ((1224015169369967242686876590163527894675755247512906350555463076830093426813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G026082P06AtanH3 : Rat := ((144635927109552463349789722945389156941228771847919 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G026082P06AtanH4 : Rat := ((13293083459119438634028335 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G026082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G026082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G026082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G026082P06AtanP1 : Rat := ((566728515720254193289 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G026082P06AtanP2 : Rat := ((321181210530482404289161974620388172637521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G026082P06AtanP3 : Rat := ((182022550721174768906643472316379789318487884906389551267796569 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G026082P06AtanP4 : Rat := ((103157369997826061268016047049541022882451430395020335038086202401430560009657025441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G026082P06AtanP5 : Rat := ((58462223184473045240320852782891701714926556761307682344826567944559453950975254226802175023578804465449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G026082P06AtanP6 : Rat := ((33132208971042641384188960851314328475389474126735957263373412059758109284370305011661095337809993853977616942216040368171761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G026082P06AtanH6_exact : hsum (-q11EdgeS003G026082P06AtanDown ^ 2) 6 0 = q11EdgeS003G026082P06AtanH6 := by
  have hBridge1 : q11EdgeS003G026082P06AtanDown = N3.frac (23806060483) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23806060483 : Int) * (23806060483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (566728515720254193289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082P06AtanDown * q11EdgeS003G026082P06AtanDown) = N3.frac (566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P06AtanDown ^ 2) = (q11EdgeS003G026082P06AtanDown * q11EdgeS003G026082P06AtanDown) := pow_two q11EdgeS003G026082P06AtanDown
  have hBridge8 : (q11EdgeS003G026082P06AtanDown ^ 2) = N3.frac (566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P06AtanDown ^ 2)) = N3.frac (-566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G026082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G026082P06AtanH5_exact : hsum (-q11EdgeS003G026082P06AtanDown ^ 2) 5 1 = q11EdgeS003G026082P06AtanH5 := by
  have hBridge1 : q11EdgeS003G026082P06AtanDown = N3.frac (23806060483) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23806060483 : Int) * (23806060483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (566728515720254193289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082P06AtanDown * q11EdgeS003G026082P06AtanDown) = N3.frac (566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P06AtanDown ^ 2) = (q11EdgeS003G026082P06AtanDown * q11EdgeS003G026082P06AtanDown) := pow_two q11EdgeS003G026082P06AtanDown
  have hBridge8 : (q11EdgeS003G026082P06AtanDown ^ 2) = N3.frac (566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P06AtanDown ^ 2)) = N3.frac (-566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-566728515720254193289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P06AtanDown ^ 2)) * q11EdgeS003G026082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G026082P06AtanDown ^ 2)) * q11EdgeS003G026082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G026082P06AtanDown ^ 2)) * q11EdgeS003G026082P06AtanH6)) = q11EdgeS003G026082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P06AtanDown ^ 2) 5 0 q11EdgeS003G026082P06AtanH6 q11EdgeS003G026082P06AtanH5 q11EdgeS003G026082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8b8113de5c84c439 : q11EdgeS003G026082P06AtanH4 = N3.frac (13293083459119438634028335) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G026082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P06AtanH4_exact : hsum (-q11EdgeS003G026082P06AtanDown ^ 2) 4 2 = q11EdgeS003G026082P06AtanH4 := by
  have hBridge1 : q11EdgeS003G026082P06AtanDown = N3.frac (23806060483) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23806060483 : Int) * (23806060483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (566728515720254193289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082P06AtanDown * q11EdgeS003G026082P06AtanDown) = N3.frac (566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P06AtanDown ^ 2) = (q11EdgeS003G026082P06AtanDown * q11EdgeS003G026082P06AtanDown) := pow_two q11EdgeS003G026082P06AtanDown
  have hBridge8 : (q11EdgeS003G026082P06AtanDown ^ 2) = N3.frac (566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P06AtanDown ^ 2)) = N3.frac (-566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P06AtanH4 = N3.frac (13293083459119438634028335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8b8113de5c84c439
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-566728515720254193289 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-566728515720254193289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P06AtanDown ^ 2)) * q11EdgeS003G026082P06AtanH5) = N3.frac (-566728515720254193289) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-566728515720254193289 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293083459119438634028335 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G026082P06AtanDown ^ 2)) * q11EdgeS003G026082P06AtanH5)) = N3.frac (13293083459119438634028335) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293083459119438634028335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293083459119438634028335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G026082P06AtanDown ^ 2)) * q11EdgeS003G026082P06AtanH5)) = q11EdgeS003G026082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P06AtanDown ^ 2) 4 1 q11EdgeS003G026082P06AtanH5 q11EdgeS003G026082P06AtanH4 q11EdgeS003G026082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4dd788a018e5d747 : q11EdgeS003G026082P06AtanH3 = N3.frac (144635927109552463349789722945389156941228771847919) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G026082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P06AtanH3_exact : hsum (-q11EdgeS003G026082P06AtanDown ^ 2) 3 3 = q11EdgeS003G026082P06AtanH3 := by
  have hBridge1 : q11EdgeS003G026082P06AtanDown = N3.frac (23806060483) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23806060483 : Int) * (23806060483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (566728515720254193289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082P06AtanDown * q11EdgeS003G026082P06AtanDown) = N3.frac (566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P06AtanDown ^ 2) = (q11EdgeS003G026082P06AtanDown * q11EdgeS003G026082P06AtanDown) := pow_two q11EdgeS003G026082P06AtanDown
  have hBridge8 : (q11EdgeS003G026082P06AtanDown ^ 2) = N3.frac (566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P06AtanDown ^ 2)) = N3.frac (-566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P06AtanH3 = N3.frac (144635927109552463349789722945389156941228771847919) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4dd788a018e5d747
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P06AtanH4 = N3.frac (13293083459119438634028335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8b8113de5c84c439
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-566728515720254193289 : Int) * (13293083459119438634028335 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-7533569458132221767867927646123143529792843815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P06AtanDown ^ 2)) * q11EdgeS003G026082P06AtanH4) = N3.frac (-7533569458132221767867927646123143529792843815) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-7533569458132221767867927646123143529792843815 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144635927109552463349789722945389156941228771847919 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G026082P06AtanDown ^ 2)) * q11EdgeS003G026082P06AtanH4)) = N3.frac (144635927109552463349789722945389156941228771847919) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144635927109552463349789722945389156941228771847919 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144635927109552463349789722945389156941228771847919 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G026082P06AtanDown ^ 2)) * q11EdgeS003G026082P06AtanH4)) = q11EdgeS003G026082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P06AtanDown ^ 2) 3 2 q11EdgeS003G026082P06AtanH4 q11EdgeS003G026082P06AtanH3 q11EdgeS003G026082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3ac8930de84c9484 : q11EdgeS003G026082P06AtanH2 = N3.frac (1224015169369967242686876590163527894675755247512906350555463076830093426813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G026082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P06AtanH2_exact : hsum (-q11EdgeS003G026082P06AtanDown ^ 2) 2 4 = q11EdgeS003G026082P06AtanH2 := by
  have hBridge1 : q11EdgeS003G026082P06AtanDown = N3.frac (23806060483) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23806060483 : Int) * (23806060483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (566728515720254193289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082P06AtanDown * q11EdgeS003G026082P06AtanDown) = N3.frac (566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P06AtanDown ^ 2) = (q11EdgeS003G026082P06AtanDown * q11EdgeS003G026082P06AtanDown) := pow_two q11EdgeS003G026082P06AtanDown
  have hBridge8 : (q11EdgeS003G026082P06AtanDown ^ 2) = N3.frac (566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P06AtanDown ^ 2)) = N3.frac (-566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P06AtanH2 = N3.frac (1224015169369967242686876590163527894675755247512906350555463076830093426813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3ac8930de84c9484
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P06AtanH3 = N3.frac (144635927109552463349789722945389156941228771847919) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4dd788a018e5d747
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-566728515720254193289 : Int) * (144635927109552463349789722945389156941228771847919 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-81969304290619542869715570262927358538218604379517484562004133138415591 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P06AtanDown ^ 2)) * q11EdgeS003G026082P06AtanH3) = N3.frac (-81969304290619542869715570262927358538218604379517484562004133138415591) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-81969304290619542869715570262927358538218604379517484562004133138415591 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224015169369967242686876590163527894675755247512906350555463076830093426813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G026082P06AtanDown ^ 2)) * q11EdgeS003G026082P06AtanH3)) = N3.frac (1224015169369967242686876590163527894675755247512906350555463076830093426813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224015169369967242686876590163527894675755247512906350555463076830093426813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224015169369967242686876590163527894675755247512906350555463076830093426813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G026082P06AtanDown ^ 2)) * q11EdgeS003G026082P06AtanH3)) = q11EdgeS003G026082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P06AtanDown ^ 2) 2 3 q11EdgeS003G026082P06AtanH3 q11EdgeS003G026082P06AtanH2 q11EdgeS003G026082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3a7cefbacd84f1d1 : q11EdgeS003G026082P06AtanH1 = N3.frac (2466371342188495028086815427987135260611937725287637567775424473132859403426096757835378511534487323) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G026082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P06AtanH1_exact : hsum (-q11EdgeS003G026082P06AtanDown ^ 2) 1 5 = q11EdgeS003G026082P06AtanH1 := by
  have hBridge1 : q11EdgeS003G026082P06AtanDown = N3.frac (23806060483) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23806060483 : Int) * (23806060483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (566728515720254193289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082P06AtanDown * q11EdgeS003G026082P06AtanDown) = N3.frac (566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P06AtanDown ^ 2) = (q11EdgeS003G026082P06AtanDown * q11EdgeS003G026082P06AtanDown) := pow_two q11EdgeS003G026082P06AtanDown
  have hBridge8 : (q11EdgeS003G026082P06AtanDown ^ 2) = N3.frac (566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P06AtanDown ^ 2)) = N3.frac (-566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P06AtanH1 = N3.frac (2466371342188495028086815427987135260611937725287637567775424473132859403426096757835378511534487323) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3a7cefbacd84f1d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P06AtanH2 = N3.frac (1224015169369967242686876590163527894675755247512906350555463076830093426813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3ac8930de84c9484
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-566728515720254193289 : Int) * (1224015169369967242686876590163527894675755247512906350555463076830093426813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-693684300156117079434642638697431754185998034296381513408583901804379850543077441142698877257957 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P06AtanDown ^ 2)) * q11EdgeS003G026082P06AtanH2) = N3.frac (-693684300156117079434642638697431754185998034296381513408583901804379850543077441142698877257957) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-693684300156117079434642638697431754185998034296381513408583901804379850543077441142698877257957 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466371342188495028086815427987135260611937725287637567775424473132859403426096757835378511534487323 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G026082P06AtanDown ^ 2)) * q11EdgeS003G026082P06AtanH2)) = N3.frac (2466371342188495028086815427987135260611937725287637567775424473132859403426096757835378511534487323) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466371342188495028086815427987135260611937725287637567775424473132859403426096757835378511534487323 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466371342188495028086815427987135260611937725287637567775424473132859403426096757835378511534487323 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G026082P06AtanDown ^ 2)) * q11EdgeS003G026082P06AtanH2)) = q11EdgeS003G026082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P06AtanDown ^ 2) 1 4 q11EdgeS003G026082P06AtanH2 q11EdgeS003G026082P06AtanH1 q11EdgeS003G026082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6e998cb5accd76ef : q11EdgeS003G026082P06AtanH0 = N3.frac (8946098064601164806218988324133622249303937917314732553188780939156328069064731426159774269314327956613865137792240502372493) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G026082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P06AtanH0_exact : hsum (-q11EdgeS003G026082P06AtanDown ^ 2) 0 6 = q11EdgeS003G026082P06AtanH0 := by
  have hBridge1 : q11EdgeS003G026082P06AtanDown = N3.frac (23806060483) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23806060483 : Int) * (23806060483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (566728515720254193289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082P06AtanDown * q11EdgeS003G026082P06AtanDown) = N3.frac (566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P06AtanDown ^ 2) = (q11EdgeS003G026082P06AtanDown * q11EdgeS003G026082P06AtanDown) := pow_two q11EdgeS003G026082P06AtanDown
  have hBridge8 : (q11EdgeS003G026082P06AtanDown ^ 2) = N3.frac (566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P06AtanDown ^ 2)) = N3.frac (-566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P06AtanH0 = N3.frac (8946098064601164806218988324133622249303937917314732553188780939156328069064731426159774269314327956613865137792240502372493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6e998cb5accd76ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P06AtanH1 = N3.frac (2466371342188495028086815427987135260611937725287637567775424473132859403426096757835378511534487323) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3a7cefbacd84f1d1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-566728515720254193289 : Int) * (2466371342188495028086815427987135260611937725287637567775424473132859403426096757835378511534487323 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1397762969973456938771606856813895248492654838526918769453731257015941223623313231946879801349629311539353093329562175347 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P06AtanDown ^ 2)) * q11EdgeS003G026082P06AtanH1) = N3.frac (-1397762969973456938771606856813895248492654838526918769453731257015941223623313231946879801349629311539353093329562175347) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1397762969973456938771606856813895248492654838526918769453731257015941223623313231946879801349629311539353093329562175347 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946098064601164806218988324133622249303937917314732553188780939156328069064731426159774269314327956613865137792240502372493 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G026082P06AtanDown ^ 2)) * q11EdgeS003G026082P06AtanH1)) = N3.frac (8946098064601164806218988324133622249303937917314732553188780939156328069064731426159774269314327956613865137792240502372493) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946098064601164806218988324133622249303937917314732553188780939156328069064731426159774269314327956613865137792240502372493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946098064601164806218988324133622249303937917314732553188780939156328069064731426159774269314327956613865137792240502372493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G026082P06AtanDown ^ 2)) * q11EdgeS003G026082P06AtanH1)) = q11EdgeS003G026082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P06AtanDown ^ 2) 0 5 q11EdgeS003G026082P06AtanH1 q11EdgeS003G026082P06AtanH0 q11EdgeS003G026082P06AtanH1_exact hBridge33
theorem q11EdgeS003G026082P06AtanP0_exact : (q11EdgeS003G026082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G026082P06AtanP0 := by
  have hBridge1 : q11EdgeS003G026082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G026082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2c4837f86d2e2bf8 : q11EdgeS003G026082P06AtanP1 = N3.frac (566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G026082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P06AtanP1_exact : (q11EdgeS003G026082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G026082P06AtanP1 := by
  have hBridge1 : q11EdgeS003G026082P06AtanP1 = N3.frac (566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2c4837f86d2e2bf8
  have hBridge2 : q11EdgeS003G026082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G026082P06AtanDown = N3.frac (23806060483) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23806060483 : Int) * (23806060483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (566728515720254193289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082P06AtanDown * q11EdgeS003G026082P06AtanDown) = N3.frac (566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P06AtanDown ^ 2) = (q11EdgeS003G026082P06AtanDown * q11EdgeS003G026082P06AtanDown) := pow_two q11EdgeS003G026082P06AtanDown
  have hBridge10 : (q11EdgeS003G026082P06AtanDown ^ 2) = N3.frac (566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (566728515720254193289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (566728515720254193289 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P06AtanP0 * (q11EdgeS003G026082P06AtanDown ^ 2)) = N3.frac (566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (566728515720254193289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (566728515720254193289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P06AtanP0 * (q11EdgeS003G026082P06AtanDown ^ 2)) = q11EdgeS003G026082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P06AtanDown ^ 2) 0 q11EdgeS003G026082P06AtanP0 q11EdgeS003G026082P06AtanP1 q11EdgeS003G026082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_09f26c87f6bdd98d : q11EdgeS003G026082P06AtanP2 = N3.frac (321181210530482404289161974620388172637521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G026082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P06AtanP2_exact : (q11EdgeS003G026082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G026082P06AtanP2 := by
  have hBridge1 : q11EdgeS003G026082P06AtanP2 = N3.frac (321181210530482404289161974620388172637521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_09f26c87f6bdd98d
  have hBridge2 : q11EdgeS003G026082P06AtanP1 = N3.frac (566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2c4837f86d2e2bf8
  have hBridge3 : q11EdgeS003G026082P06AtanDown = N3.frac (23806060483) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23806060483 : Int) * (23806060483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (566728515720254193289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082P06AtanDown * q11EdgeS003G026082P06AtanDown) = N3.frac (566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P06AtanDown ^ 2) = (q11EdgeS003G026082P06AtanDown * q11EdgeS003G026082P06AtanDown) := pow_two q11EdgeS003G026082P06AtanDown
  have hBridge10 : (q11EdgeS003G026082P06AtanDown ^ 2) = N3.frac (566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (566728515720254193289 : Int) * (566728515720254193289 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (321181210530482404289161974620388172637521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P06AtanP1 * (q11EdgeS003G026082P06AtanDown ^ 2)) = N3.frac (321181210530482404289161974620388172637521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (321181210530482404289161974620388172637521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (321181210530482404289161974620388172637521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P06AtanP1 * (q11EdgeS003G026082P06AtanDown ^ 2)) = q11EdgeS003G026082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P06AtanDown ^ 2) 1 q11EdgeS003G026082P06AtanP1 q11EdgeS003G026082P06AtanP2 q11EdgeS003G026082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ba5e09e4a63e1123 : q11EdgeS003G026082P06AtanP3 = N3.frac (182022550721174768906643472316379789318487884906389551267796569) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G026082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P06AtanP3_exact : (q11EdgeS003G026082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G026082P06AtanP3 := by
  have hBridge1 : q11EdgeS003G026082P06AtanP3 = N3.frac (182022550721174768906643472316379789318487884906389551267796569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ba5e09e4a63e1123
  have hBridge2 : q11EdgeS003G026082P06AtanP2 = N3.frac (321181210530482404289161974620388172637521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_09f26c87f6bdd98d
  have hBridge3 : q11EdgeS003G026082P06AtanDown = N3.frac (23806060483) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23806060483 : Int) * (23806060483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (566728515720254193289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082P06AtanDown * q11EdgeS003G026082P06AtanDown) = N3.frac (566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P06AtanDown ^ 2) = (q11EdgeS003G026082P06AtanDown * q11EdgeS003G026082P06AtanDown) := pow_two q11EdgeS003G026082P06AtanDown
  have hBridge10 : (q11EdgeS003G026082P06AtanDown ^ 2) = N3.frac (566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (321181210530482404289161974620388172637521 : Int) * (566728515720254193289 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (182022550721174768906643472316379789318487884906389551267796569 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P06AtanP2 * (q11EdgeS003G026082P06AtanDown ^ 2)) = N3.frac (182022550721174768906643472316379789318487884906389551267796569) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (182022550721174768906643472316379789318487884906389551267796569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (182022550721174768906643472316379789318487884906389551267796569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P06AtanP2 * (q11EdgeS003G026082P06AtanDown ^ 2)) = q11EdgeS003G026082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P06AtanDown ^ 2) 2 q11EdgeS003G026082P06AtanP2 q11EdgeS003G026082P06AtanP3 q11EdgeS003G026082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4bc55362755eb126 : q11EdgeS003G026082P06AtanP4 = N3.frac (103157369997826061268016047049541022882451430395020335038086202401430560009657025441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G026082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P06AtanP4_exact : (q11EdgeS003G026082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G026082P06AtanP4 := by
  have hBridge1 : q11EdgeS003G026082P06AtanP4 = N3.frac (103157369997826061268016047049541022882451430395020335038086202401430560009657025441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4bc55362755eb126
  have hBridge2 : q11EdgeS003G026082P06AtanP3 = N3.frac (182022550721174768906643472316379789318487884906389551267796569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ba5e09e4a63e1123
  have hBridge3 : q11EdgeS003G026082P06AtanDown = N3.frac (23806060483) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23806060483 : Int) * (23806060483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (566728515720254193289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082P06AtanDown * q11EdgeS003G026082P06AtanDown) = N3.frac (566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P06AtanDown ^ 2) = (q11EdgeS003G026082P06AtanDown * q11EdgeS003G026082P06AtanDown) := pow_two q11EdgeS003G026082P06AtanDown
  have hBridge10 : (q11EdgeS003G026082P06AtanDown ^ 2) = N3.frac (566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (182022550721174768906643472316379789318487884906389551267796569 : Int) * (566728515720254193289 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (103157369997826061268016047049541022882451430395020335038086202401430560009657025441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P06AtanP3 * (q11EdgeS003G026082P06AtanDown ^ 2)) = N3.frac (103157369997826061268016047049541022882451430395020335038086202401430560009657025441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (103157369997826061268016047049541022882451430395020335038086202401430560009657025441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (103157369997826061268016047049541022882451430395020335038086202401430560009657025441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P06AtanP3 * (q11EdgeS003G026082P06AtanDown ^ 2)) = q11EdgeS003G026082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P06AtanDown ^ 2) 3 q11EdgeS003G026082P06AtanP3 q11EdgeS003G026082P06AtanP4 q11EdgeS003G026082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fac35ef428c1738a : q11EdgeS003G026082P06AtanP5 = N3.frac (58462223184473045240320852782891701714926556761307682344826567944559453950975254226802175023578804465449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G026082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P06AtanP5_exact : (q11EdgeS003G026082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G026082P06AtanP5 := by
  have hBridge1 : q11EdgeS003G026082P06AtanP5 = N3.frac (58462223184473045240320852782891701714926556761307682344826567944559453950975254226802175023578804465449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fac35ef428c1738a
  have hBridge2 : q11EdgeS003G026082P06AtanP4 = N3.frac (103157369997826061268016047049541022882451430395020335038086202401430560009657025441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4bc55362755eb126
  have hBridge3 : q11EdgeS003G026082P06AtanDown = N3.frac (23806060483) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23806060483 : Int) * (23806060483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (566728515720254193289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082P06AtanDown * q11EdgeS003G026082P06AtanDown) = N3.frac (566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P06AtanDown ^ 2) = (q11EdgeS003G026082P06AtanDown * q11EdgeS003G026082P06AtanDown) := pow_two q11EdgeS003G026082P06AtanDown
  have hBridge10 : (q11EdgeS003G026082P06AtanDown ^ 2) = N3.frac (566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (103157369997826061268016047049541022882451430395020335038086202401430560009657025441 : Int) * (566728515720254193289 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (58462223184473045240320852782891701714926556761307682344826567944559453950975254226802175023578804465449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P06AtanP4 * (q11EdgeS003G026082P06AtanDown ^ 2)) = N3.frac (58462223184473045240320852782891701714926556761307682344826567944559453950975254226802175023578804465449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58462223184473045240320852782891701714926556761307682344826567944559453950975254226802175023578804465449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (58462223184473045240320852782891701714926556761307682344826567944559453950975254226802175023578804465449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P06AtanP4 * (q11EdgeS003G026082P06AtanDown ^ 2)) = q11EdgeS003G026082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P06AtanDown ^ 2) 4 q11EdgeS003G026082P06AtanP4 q11EdgeS003G026082P06AtanP5 q11EdgeS003G026082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_defedea9a744808e : q11EdgeS003G026082P06AtanP6 = N3.frac (33132208971042641384188960851314328475389474126735957263373412059758109284370305011661095337809993853977616942216040368171761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G026082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P06AtanP6_exact : (q11EdgeS003G026082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G026082P06AtanP6 := by
  have hBridge1 : q11EdgeS003G026082P06AtanP6 = N3.frac (33132208971042641384188960851314328475389474126735957263373412059758109284370305011661095337809993853977616942216040368171761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_defedea9a744808e
  have hBridge2 : q11EdgeS003G026082P06AtanP5 = N3.frac (58462223184473045240320852782891701714926556761307682344826567944559453950975254226802175023578804465449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fac35ef428c1738a
  have hBridge3 : q11EdgeS003G026082P06AtanDown = N3.frac (23806060483) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23806060483 : Int) * (23806060483 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (566728515720254193289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082P06AtanDown * q11EdgeS003G026082P06AtanDown) = N3.frac (566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P06AtanDown ^ 2) = (q11EdgeS003G026082P06AtanDown * q11EdgeS003G026082P06AtanDown) := pow_two q11EdgeS003G026082P06AtanDown
  have hBridge10 : (q11EdgeS003G026082P06AtanDown ^ 2) = N3.frac (566728515720254193289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58462223184473045240320852782891701714926556761307682344826567944559453950975254226802175023578804465449 : Int) * (566728515720254193289 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (33132208971042641384188960851314328475389474126735957263373412059758109284370305011661095337809993853977616942216040368171761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P06AtanP5 * (q11EdgeS003G026082P06AtanDown ^ 2)) = N3.frac (33132208971042641384188960851314328475389474126735957263373412059758109284370305011661095337809993853977616942216040368171761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33132208971042641384188960851314328475389474126735957263373412059758109284370305011661095337809993853977616942216040368171761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (33132208971042641384188960851314328475389474126735957263373412059758109284370305011661095337809993853977616942216040368171761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P06AtanP5 * (q11EdgeS003G026082P06AtanDown ^ 2)) = q11EdgeS003G026082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P06AtanDown ^ 2) 5 q11EdgeS003G026082P06AtanP5 q11EdgeS003G026082P06AtanP6 q11EdgeS003G026082P06AtanP5_exact hBridge19
def q11EdgeS003G026082P06AtanSeries : QI := ⟨((3347065355437343890835636095285037898270994576922339478824084529900468076398992856021237601511083278331720595764164214325760497977129958105461391549184276475477 : Rat) / (45045 * 2 ^ 520)), ((3347065355577963054290085984626573197159430836171341327111374636807354295500778326310567118168018429005015552652514461269140329779503794141223175417161557954987 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G026082P06AtanShifted : QI := ⟨((3931408472893875086837312837236456757140071728626997807862031926399140798956949631170223157958124902344651104424709609152319329057661429447707432236164308923259424372114222149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3931408472907285575324906936275736562657248927107949422791154071098413089307668995032102726950079950671253625930250978339896781159273815320171034666262319720764554863788004283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G026082P06AtanPositive : QI := ⟨((19229964505553211354648061691589661894272183886823977135096628255574204064877032657576503220749807400815423200067602116070332434300458280086932737312352624422720364868358007877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19229964505566621843209380730595282555056733150251728351931549720755481281948889451276327963171286731804384172227553661637340731745333637658701435403005338985269087122663510971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G026082P06AtanValue : QI := ⟨((1433949595973 : Rat) / 1099511627776), ((1433949595975 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c83a5514ab2293f5 : q11EdgeS003G026082P06AtanSeries.lo = N3.frac (3347065355437343890835636095285037898270994576922339478824084529900468076398992856021237601511083278331720595764164214325760497977129958105461391549184276475477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_be2c94349a3361eb : q11EdgeS003G026082P06AtanSeries.hi = N3.frac (3347065355577963054290085984626573197159430836171341327111374636807354295500778326310567118168018429005015552652514461269140329779503794141223175417161557954987) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P06AtanSeries_exact : atser q11EdgeS003G026082P06AtanRatio = q11EdgeS003G026082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G026082P06AtanRatio q11EdgeS003G026082P06AtanDown q11EdgeS003G026082P06AtanUp q11EdgeS003G026082P06AtanH0 q11EdgeS003G026082P06AtanP6 q11EdgeS003G026082P06AtanSeries
    q11EdgeS003G026082P06AtanDown_exact q11EdgeS003G026082P06AtanUp_exact q11EdgeS003G026082P06AtanH0_exact q11EdgeS003G026082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P06AtanDown = N3.frac (23806060483) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G026082P06AtanUp = N3.frac (5951515121) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G026082P06AtanH0 = N3.frac (8946098064601164806218988324133622249303937917314732553188780939156328069064731426159774269314327956613865137792240502372493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6e998cb5accd76ef
  have hBridge7 : q11EdgeS003G026082P06AtanP6 = N3.frac (33132208971042641384188960851314328475389474126735957263373412059758109284370305011661095337809993853977616942216040368171761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_defedea9a744808e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (23806060483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23806060483 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G026082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (23806060483 : Int) * (8946098064601164806218988324133622249303937917314732553188780939156328069064731426159774269314327956613865137792240502372493 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (212971351612744570649100210587395819840804050709671576108181133554593089004345597573310434676924022273647473346687206487561873353494119 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G026082P06AtanDown * q11EdgeS003G026082P06AtanH0) = N3.frac (212971351612744570649100210587395819840804050709671576108181133554593089004345597573310434676924022273647473346687206487561873353494119) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (23806060483 : Int) * (33132208971042641384188960851314328475389474126735957263373412059758109284370305011661095337809993853977616942216040368171761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (788747370700036316364081241927308073729650998042639805982770608108683159973443327676762055909934030449649419054600573057466530498620563 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G026082P06AtanDown * q11EdgeS003G026082P06AtanP6) = N3.frac (788747370700036316364081241927308073729650998042639805982770608108683159973443327676762055909934030449649419054600573057466530498620563) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (788747370700036316364081241927308073729650998042639805982770608108683159973443327676762055909934030449649419054600573057466530498620563 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (788747370700036316364081241927308073729650998042639805982770608108683159973443327676762055909934030449649419054600573057466530498620563 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G026082P06AtanDown * q11EdgeS003G026082P06AtanP6) / (13 : Rat)) = N3.frac (788747370700036316364081241927308073729650998042639805982770608108683159973443327676762055909934030449649419054600573057466530498620563) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((212971351612744570649100210587395819840804050709671576108181133554593089004345597573310434676924022273647473346687206487561873353494119 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (788747370700036316364081241927308073729650998042639805982770608108683159973443327676762055909934030449649419054600573057466530498620563 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3347065355437343890835636095285037898270994576922339478824084529900468076398992856021237601511083278331720595764164214325760497977129958105461391549184276475477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G026082P06AtanDown * q11EdgeS003G026082P06AtanH0) - ((q11EdgeS003G026082P06AtanDown * q11EdgeS003G026082P06AtanP6) / (13 : Rat))) = N3.frac (3347065355437343890835636095285037898270994576922339478824084529900468076398992856021237601511083278331720595764164214325760497977129958105461391549184276475477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((212971351612744570649100210587395819840804050709671576108181133554593089004345597573310434676924022273647473346687206487561873353494119 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (788747370700036316364081241927308073729650998042639805982770608108683159973443327676762055909934030449649419054600573057466530498620563 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3347065355437343890841102114563989149943397659928895723775031011316903570254453456335430775809699240592520556811620057156776568451178340076749634605539716977067 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G026082P06AtanDown * q11EdgeS003G026082P06AtanH0) + ((q11EdgeS003G026082P06AtanDown * q11EdgeS003G026082P06AtanP6) / (13 : Rat))) = N3.frac (3347065355437343890841102114563989149943397659928895723775031011316903570254453456335430775809699240592520556811620057156776568451178340076749634605539716977067) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5951515121 : Int) * 1099511627776 - (23806060483 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G026082P06AtanUp - q11EdgeS003G026082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3347065355437343890841102114563989149943397659928895723775031011316903570254453456335430775809699240592520556811620057156776568451178340076749634605539716977067 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3347065355577963054290085984626573197159430836171341327111374636807354295500778326310567118168018429005015552652514461269140329779503794141223175417161557954987 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G026082P06AtanDown * q11EdgeS003G026082P06AtanH0) + ((q11EdgeS003G026082P06AtanDown * q11EdgeS003G026082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G026082P06AtanUp - q11EdgeS003G026082P06AtanDown)) = N3.frac (3347065355577963054290085984626573197159430836171341327111374636807354295500778326310567118168018429005015552652514461269140329779503794141223175417161557954987) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G026082P06AtanSeries.lo = N3.frac (3347065355437343890835636095285037898270994576922339478824084529900468076398992856021237601511083278331720595764164214325760497977129958105461391549184276475477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c83a5514ab2293f5
  have hBridge52 : q11EdgeS003G026082P06AtanSeries.hi = N3.frac (3347065355577963054290085984626573197159430836171341327111374636807354295500778326310567118168018429005015552652514461269140329779503794141223175417161557954987) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be2c94349a3361eb
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3347065355437343890835636095285037898270994576922339478824084529900468076398992856021237601511083278331720595764164214325760497977129958105461391549184276475477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3347065355437343890835636095285037898270994576922339478824084529900468076398992856021237601511083278331720595764164214325760497977129958105461391549184276475477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G026082P06AtanDown * q11EdgeS003G026082P06AtanH0) - ((q11EdgeS003G026082P06AtanDown * q11EdgeS003G026082P06AtanP6) / (13 : Rat))) = q11EdgeS003G026082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3347065355577963054290085984626573197159430836171341327111374636807354295500778326310567118168018429005015552652514461269140329779503794141223175417161557954987 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3347065355577963054290085984626573197159430836171341327111374636807354295500778326310567118168018429005015552652514461269140329779503794141223175417161557954987 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G026082P06AtanDown * q11EdgeS003G026082P06AtanH0) + ((q11EdgeS003G026082P06AtanDown * q11EdgeS003G026082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G026082P06AtanUp - q11EdgeS003G026082P06AtanDown)) = q11EdgeS003G026082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a4456050b8c2f227 : q11EdgeS003G026082P06AtanShifted.lo = N3.frac (3931408472893875086837312837236456757140071728626997807862031926399140798956949631170223157958124902344651104424709609152319329057661429447707432236164308923259424372114222149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e12492e21495c2d4 : q11EdgeS003G026082P06AtanShifted.hi = N3.frac (3931408472907285575324906936275736562657248927107949422791154071098413089307668995032102726950079950671253625930250978339896781159273815320171034666262319720764554863788004283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P06AtanShifted_exact : atanS q11EdgeS003G026082P06AtanReduced = q11EdgeS003G026082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G026082P06AtanReduced q11EdgeS003G026082P06AtanRatio q11EdgeS003G026082P06AtanIndex q11EdgeS003G026082P06AtanSeries q11EdgeS003G026082P06AtanShifted
    q11EdgeS003G026082P06AtanIndex_exact q11EdgeS003G026082P06AtanRatio_exact q11EdgeS003G026082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G026082P06AtanSeries.lo = N3.frac (3347065355437343890835636095285037898270994576922339478824084529900468076398992856021237601511083278331720595764164214325760497977129958105461391549184276475477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c83a5514ab2293f5
  have hBridge9 : q11EdgeS003G026082P06AtanSeries.hi = N3.frac (3347065355577963054290085984626573197159430836171341327111374636807354295500778326310567118168018429005015552652514461269140329779503794141223175417161557954987) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be2c94349a3361eb
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3347065355437343890835636095285037898270994576922339478824084529900468076398992856021237601511083278331720595764164214325760497977129958105461391549184276475477 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3931408472893875086837312837236456757140071728626997807862031926399140798956949631170223157958124902344651104424709609152319329057661429447707432236164308923259424372114222149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G026082P06AtanSeries.lo) = N3.frac (3931408472893875086837312837236456757140071728626997807862031926399140798956949631170223157958124902344651104424709609152319329057661429447707432236164308923259424372114222149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3347065355577963054290085984626573197159430836171341327111374636807354295500778326310567118168018429005015552652514461269140329779503794141223175417161557954987 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3931408472907285575324906936275736562657248927107949422791154071098413089307668995032102726950079950671253625930250978339896781159273815320171034666262319720764554863788004283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G026082P06AtanSeries.hi) = N3.frac (3931408472907285575324906936275736562657248927107949422791154071098413089307668995032102726950079950671253625930250978339896781159273815320171034666262319720764554863788004283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G026082P06AtanShifted.lo = N3.frac (3931408472893875086837312837236456757140071728626997807862031926399140798956949631170223157958124902344651104424709609152319329057661429447707432236164308923259424372114222149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4456050b8c2f227
  have hBridge21 : q11EdgeS003G026082P06AtanShifted.hi = N3.frac (3931408472907285575324906936275736562657248927107949422791154071098413089307668995032102726950079950671253625930250978339896781159273815320171034666262319720764554863788004283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e12492e21495c2d4
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3931408472893875086837312837236456757140071728626997807862031926399140798956949631170223157958124902344651104424709609152319329057661429447707432236164308923259424372114222149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3931408472893875086837312837236456757140071728626997807862031926399140798956949631170223157958124902344651104424709609152319329057661429447707432236164308923259424372114222149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G026082P06AtanSeries.lo) = q11EdgeS003G026082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3931408472907285575324906936275736562657248927107949422791154071098413089307668995032102726950079950671253625930250978339896781159273815320171034666262319720764554863788004283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3931408472907285575324906936275736562657248927107949422791154071098413089307668995032102726950079950671253625930250978339896781159273815320171034666262319720764554863788004283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G026082P06AtanSeries.hi) = q11EdgeS003G026082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G026082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_02ad9b48d4afc10a : q11EdgeS003G026082P06AtanPositive.lo = N3.frac (19229964505553211354648061691589661894272183886823977135096628255574204064877032657576503220749807400815423200067602116070332434300458280086932737312352624422720364868358007877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3ca53f2aecb06f59 : q11EdgeS003G026082P06AtanPositive.hi = N3.frac (19229964505566621843209380730595282555056733150251728351931549720755481281948889451276327963171286731804384172227553661637340731745333637658701435403005338985269087122663510971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P06AtanPositive_exact : atanP q11EdgeS003G026082P06AtanMagnitude = q11EdgeS003G026082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G026082P06AtanMagnitude q11EdgeS003G026082P06AtanReduced q11EdgeS003G026082P06AtanShifted q11EdgeS003G026082P06AtanPositive
    q11EdgeS003G026082P06AtanReduced_exact q11EdgeS003G026082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P06AtanMagnitude = N3.frac (429826636060034133009) (117398507387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt7 : (1 : Int) * 117398507387500000000 < (429826636060034133009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312428128672534133008 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G026082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G026082P06AtanShifted.lo = N3.frac (3931408472893875086837312837236456757140071728626997807862031926399140798956949631170223157958124902344651104424709609152319329057661429447707432236164308923259424372114222149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4456050b8c2f227
  have hBridge24 : q11EdgeS003G026082P06AtanShifted.hi = N3.frac (3931408472907285575324906936275736562657248927107949422791154071098413089307668995032102726950079950671253625930250978339896781159273815320171034666262319720764554863788004283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e12492e21495c2d4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3931408472907285575324906936275736562657248927107949422791154071098413089307668995032102726950079950671253625930250978339896781159273815320171034666262319720764554863788004283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19229964505553211354648061691589661894272183886823977135096628255574204064877032657576503220749807400815423200067602116070332434300458280086932737312352624422720364868358007877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G026082P06AtanShifted.hi) = N3.frac (19229964505553211354648061691589661894272183886823977135096628255574204064877032657576503220749807400815423200067602116070332434300458280086932737312352624422720364868358007877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3931408472893875086837312837236456757140071728626997807862031926399140798956949631170223157958124902344651104424709609152319329057661429447707432236164308923259424372114222149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19229964505566621843209380730595282555056733150251728351931549720755481281948889451276327963171286731804384172227553661637340731745333637658701435403005338985269087122663510971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G026082P06AtanShifted.lo) = N3.frac (19229964505566621843209380730595282555056733150251728351931549720755481281948889451276327963171286731804384172227553661637340731745333637658701435403005338985269087122663510971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G026082P06AtanPositive.lo = N3.frac (19229964505553211354648061691589661894272183886823977135096628255574204064877032657576503220749807400815423200067602116070332434300458280086932737312352624422720364868358007877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02ad9b48d4afc10a
  have hBridge46 : q11EdgeS003G026082P06AtanPositive.hi = N3.frac (19229964505566621843209380730595282555056733150251728351931549720755481281948889451276327963171286731804384172227553661637340731745333637658701435403005338985269087122663510971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ca53f2aecb06f59
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19229964505553211354648061691589661894272183886823977135096628255574204064877032657576503220749807400815423200067602116070332434300458280086932737312352624422720364868358007877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19229964505553211354648061691589661894272183886823977135096628255574204064877032657576503220749807400815423200067602116070332434300458280086932737312352624422720364868358007877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G026082P06AtanShifted.hi) = q11EdgeS003G026082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19229964505566621843209380730595282555056733150251728351931549720755481281948889451276327963171286731804384172227553661637340731745333637658701435403005338985269087122663510971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19229964505566621843209380730595282555056733150251728351931549720755481281948889451276327963171286731804384172227553661637340731745333637658701435403005338985269087122663510971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G026082P06AtanShifted.lo) = q11EdgeS003G026082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G026082P06AtanValue_exact : atanI q11EdgeS003G026082P06AtanArgument = q11EdgeS003G026082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G026082P06AtanArgument q11EdgeS003G026082P06AtanMagnitude q11EdgeS003G026082P06AtanPositive q11EdgeS003G026082P06AtanValue
    q11EdgeS003G026082P06AtanMagnitude_exact q11EdgeS003G026082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P06AtanArgument = N3.frac (429826636060034133009) (117398507387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt7 : (0 : Int) * 117398507387500000000 ≤ (429826636060034133009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 429826636060034133009 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G026082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G026082P06AtanPositive.lo = N3.frac (19229964505553211354648061691589661894272183886823977135096628255574204064877032657576503220749807400815423200067602116070332434300458280086932737312352624422720364868358007877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02ad9b48d4afc10a
  have hBridge10 : q11EdgeS003G026082P06AtanPositive.hi = N3.frac (19229964505566621843209380730595282555056733150251728351931549720755481281948889451276327963171286731804384172227553661637340731745333637658701435403005338985269087122663510971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ca53f2aecb06f59
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1433949595973 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19229964505553211354648061691589661894272183886823977135096628255574204064877032657576503220749807400815423200067602116070332434300458280086932737312352624422720364868358007877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1884481962968050137016259981053234042448000842200961309725196170190103952342457257981420528151906899486762739618269876638856011368675037626807473995701878472957197164899991552 rfl
  have hInt13 : (19229964505553211354648061691589661894272183886823977135096628255574204064877032657576503220749807400815423200067602116070332434300458280086932737312352624422720364868358007877 : Int) * 1099511627776 < ((1433949595973 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12860506030300120916458153008306686338711863254200024034502289797398930733562399274490269602730128376399406329034324463222163120742265715381910878530642313527042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G026082P06AtanPositive.lo) = N3.frac (1433949595973) 1099511627776 := root129_rdn_cert (1433949595973 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1433949595975 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19229964505566621843209380730595282555056733150251728351931549720755481281948889451276327963171286731804384172227553661637340731745333637658701435403005338985269087122663510971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1884482077027204050271856144089803523196702539129210828086730063981628866096124791270389478881830010124336174634005542891122912423182265635958520450403059613317128443444330495 rfl
  have hInt17 : (19229964505566621843209380730595282555056733150251728351931549720755481281948889451276327963171286731804384172227553661637340731745333637658701435403005338985269087122663510971 : Int) * 1099511627776 ≤ (1433949595975 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12860505916240967003202556845270116857963161557271774516140755903607405819808731741201300652000205265761832894018588796969896219687758487372759832075941132386682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G026082P06AtanPositive.hi) = N3.frac (1433949595975) 1099511627776 := root129_rup_cert (1433949595975 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G026082P06AtanValue.lo = N3.frac (1433949595973) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G026082P06AtanValue.hi = N3.frac (1433949595975) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1433949595973 : Int) * 1099511627776 = (1433949595973 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G026082P06AtanPositive.lo) = q11EdgeS003G026082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1433949595975 : Int) * 1099511627776 = (1433949595975 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G026082P06AtanPositive.hi) = q11EdgeS003G026082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G026082P06 : EV := ⟨⟨((-464775248209 : Rat) / 1099511627776), ((-232387624103 : Rat) / 549755813888)⟩, ⟨((360854192379 : Rat) / 1099511627776), ((90213548095 : Rat) / 274877906944)⟩, ⟨((1433949595973 : Rat) / 1099511627776), ((1433949595975 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G026082P06AtU_exact : edge q11EdgeS003G026082P06U q11EdgeS003G026082Y = q11EdgeS003G026082P06 := by
  refine q11Edge082_exact q11EdgeS003G026082P06U q11EdgeS003G026082Y q11EdgeS003G026082P06LogArgument q11EdgeS003G026082P06AtanArgument q11EdgeS003G026082P06LogValue q11EdgeS003G026082P06AtanValue q11EdgeS003G026082P06
    q11EdgeS003G026082P06LogArgument_exact q11EdgeS003G026082P06AtanArgument_exact q11EdgeS003G026082P06LogValue_exact q11EdgeS003G026082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P06U = N3.frac (429826636060034133009) (320910158181156205000) := rfl
  have hBridge5 : q11EdgeS003G026082Y = N3.frac (23479701477500000) (64182031636231241) := rfl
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
  have hInt17 : 0 < (320910158181156205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320910158181156204999 rfl
  have hInt18 : (0 : Int) * 320910158181156205000 ≤ (429826636060034133009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 429826636060034133009 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G026082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (64182031636231241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64182031636231240 rfl
  have hInt22 : (0 : Int) * 64182031636231241 ≤ (23479701477500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23479701477500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G026082P06LogValue.lo = N3.frac (360854192379) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G026082P06LogValue.hi = N3.frac (90213548095) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (360854192379 : Int) * (1099511627776 : Int) = (360854192379 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P06LogValue.lo) = N3.frac (360854192379) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (90213548095 : Int) * (274877906944 : Int) = (90213548095 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P06LogValue.hi) = N3.frac (90213548095) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G026082P06AtanValue.lo = N3.frac (1433949595973) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G026082P06AtanValue.hi = N3.frac (1433949595975) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((360854192379 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-738657435397 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P06LogValue.lo) - (1 : Rat)) = N3.frac (-738657435397) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (352844450391616702449272750080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (429826636060034133009 : Int) * (-738657435397 : Int) * (352844450391616702449272750080000 : Int) = (-317494640657424493216710322719573 : Int) * 320910158181156205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P06LogValue.lo) - (1 : Rat))) = N3.frac (-317494640657424493216710322719573) (352844450391616702449272750080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2205277814947604390307954688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (23479701477500000 : Int) * (1433949595973 : Int) * (2205277814947604390307954688 : Int) = (1052147138975868004690859375 : Int) * 64182031636231241 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G026082Y * q11EdgeS003G026082P06AtanValue.lo) = N3.frac (1052147138975868004690859375) (2205277814947604390307954688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (352844450391616702449272750080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2205277814947604390307954688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (352844450391616702449272750080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-317494640657424493216710322719573 : Int) * 2205277814947604390307954688 + (1052147138975868004690859375 : Int) * 352844450391616702449272750080000) * (352844450391616702449272750080000 : Int) = (-149151098421285612466172822719573 : Int) * 352844450391616702449272750080000 * 2205277814947604390307954688 := rfl
  have hBridge57 : ((q11EdgeS003G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P06AtanValue.lo)) = N3.frac (-149151098421285612466172822719573) (352844450391616702449272750080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((90213548095 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-184664358849 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P06LogValue.hi) - (1 : Rat)) = N3.frac (-184664358849) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (88211112597904175612318187520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (429826636060034133009 : Int) * (-184664358849 : Int) * (88211112597904175612318187520000 : Int) = (-79373660164248666645162572146641 : Int) * 320910158181156205000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS003G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P06LogValue.hi) - (1 : Rat))) = N3.frac (-79373660164248666645162572146641) (88211112597904175612318187520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2205277814947604390307954688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (23479701477500000 : Int) * (1433949595975 : Int) * (2205277814947604390307954688 : Int) = (1052147138977335486033203125 : Int) * 64182031636231241 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G026082Y * q11EdgeS003G026082P06AtanValue.hi) = N3.frac (1052147138977335486033203125) (2205277814947604390307954688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (88211112597904175612318187520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2205277814947604390307954688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (88211112597904175612318187520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-79373660164248666645162572146641 : Int) * 2205277814947604390307954688 + (1052147138977335486033203125 : Int) * 88211112597904175612318187520000) * (88211112597904175612318187520000 : Int) = (-37287774605155247203834447146641 : Int) * 88211112597904175612318187520000 * 2205277814947604390307954688 := rfl
  have hBridge77 : ((q11EdgeS003G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P06AtanValue.hi)) = N3.frac (-37287774605155247203834447146641) (88211112597904175612318187520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (352844450391616702449272750080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-464775248209 : Int) * 352844450391616702449272750080000 ≤ (-149151098421285612466172822719573 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 165712564360042604641640201060352 rfl
  have hInt80 : (-149151098421285612466172822719573 : Int) * 1099511627776 < ((-464775248209 : Int)+1) * 352844450391616702449272750080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187131886031574097807632549019647 rfl
  have hBridge81 : (rdn ((q11EdgeS003G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P06AtanValue.lo))) = N3.frac (-464775248209) 1099511627776 := root129_rdn_cert (-464775248209 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (88211112597904175612318187520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-464775248206 : Int)-1) * 88211112597904175612318187520000 < (-37287774605155247203834447146641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47696273941216360244085295939583 rfl
  have hInt84 : (-37287774605155247203834447146641 : Int) * 1099511627776 ≤ (-464775248206 : Int) * 88211112597904175612318187520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40514838656687815368232891580416 rfl
  have hBridge85 : (rup ((q11EdgeS003G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P06AtanValue.hi))) = N3.frac (-464775248206) 1099511627776 := root129_rup_cert (-464775248206 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G026082P06.g.lo = N3.frac (-464775248209) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-464775248209 : Int) * 1099511627776 = (-464775248209 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P06AtanValue.lo))) = q11EdgeS003G026082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G026082P06.g.hi = N3.frac (-232387624103) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-464775248206 : Int) * 549755813888 = (-232387624103 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P06AtanValue.hi))) = q11EdgeS003G026082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G026082P06.l.lo = N3.frac (360854192379) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (360854192379 : Int) * 1099511627776 = (360854192379 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P06LogValue.lo) = q11EdgeS003G026082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G026082P06.l.hi = N3.frac (90213548095) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (90213548095 : Int) * 274877906944 = (90213548095 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P06LogValue.hi) = q11EdgeS003G026082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G026082P06.a.lo = N3.frac (1433949595973) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1433949595973 : Int) * 1099511627776 = (1433949595973 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G026082P06AtanValue.lo = q11EdgeS003G026082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G026082P06.a.hi = N3.frac (1433949595975) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1433949595975 : Int) * 1099511627776 = (1433949595975 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G026082P06AtanValue.hi = q11EdgeS003G026082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G026082P06_exact : edge (q11EdgeS003G026082X - pinnedEdge 6) q11EdgeS003G026082Y = q11EdgeS003G026082P06 := by
  rw [q11EdgeS003G026082P06U_exact]
  exact q11EdgeS003G026082P06AtU_exact

end Li2Lean.P0.Q11Data
end
