/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G039.Coordinates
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
def q11EdgeS003G039082P08U : Rat := ((5354083639119660310991 : Rat) / 5305610884788130045000)
def q11EdgeS003G039082P08LogArgument : Rat := ((36679481819275988792565948542524462835402081 : Rat) / 28149506860782284146139968527831702025000000)
def q11EdgeS003G039082P08AtanArgument : Rat := ((5354083639119660310991 : Rat) / 2830772015650000000000)
theorem q11EdgeS003G039082P08U_exact : q11EdgeS003G039082X - pinnedEdge 8 = q11EdgeS003G039082P08U := by
  have hBridge1 : q11EdgeS003G039082X = N3.frac (11986097245104822867241) (5305610884788130045000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11986097245104822867241 : Int) * 32 - (40 : Int) * 5305610884788130045000) * (5305610884788130045000 : Int) = (5354083639119660310991 : Int) * 5305610884788130045000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G039082X - pinnedEdge 8) = N3.frac (5354083639119660310991) (5305610884788130045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G039082P08U = N3.frac (5354083639119660310991) (5305610884788130045000) := rfl
  have hInt9 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5354083639119660310991 : Int) * 5305610884788130045000 = (5354083639119660310991 : Int) * 5305610884788130045000 := rfl
  have hBridge12 : (q11EdgeS003G039082X - pinnedEdge 8) = q11EdgeS003G039082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G039082P08LogArgument_exact : q11EdgeS003G039082P08U ^ 2 + q11EdgeS003G039082Y ^ 2 = q11EdgeS003G039082P08LogArgument := by
  have hBridge1 : q11EdgeS003G039082P08U = N3.frac (5354083639119660310991) (5305610884788130045000) := rfl
  have hInt2 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5354083639119660310991 : Int) * (5354083639119660310991 : Int) * (28149506860782284146139968527831702025000000 : Int) = (28666211614688824947643448542524462835402081 : Int) * 5305610884788130045000 * 5305610884788130045000 := rfl
  have hBridge6 : (q11EdgeS003G039082P08U * q11EdgeS003G039082P08U) = N3.frac (28666211614688824947643448542524462835402081) (28149506860782284146139968527831702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P08U ^ 2) = (q11EdgeS003G039082P08U * q11EdgeS003G039082P08U) := pow_two q11EdgeS003G039082P08U
  have hBridge8 : (q11EdgeS003G039082P08U ^ 2) = N3.frac (28666211614688824947643448542524462835402081) (28149506860782284146139968527831702025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082Y = N3.frac (566154403130000000) (1061122176957626009) := rfl
  have hInt10 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1125980274431291365845598741113268081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (566154403130000000 : Int) * (566154403130000000 : Int) * (1125980274431291365845598741113268081 : Int) = (320530808183486553796900000000000000 : Int) * 1061122176957626009 * 1061122176957626009 := rfl
  have hBridge14 : (q11EdgeS003G039082Y * q11EdgeS003G039082Y) = N3.frac (320530808183486553796900000000000000) (1125980274431291365845598741113268081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G039082Y ^ 2) = (q11EdgeS003G039082Y * q11EdgeS003G039082Y) := pow_two q11EdgeS003G039082Y
  have hBridge16 : (q11EdgeS003G039082Y ^ 2) = N3.frac (320530808183486553796900000000000000) (1125980274431291365845598741113268081) := hBridge15.trans hBridge14
  have hInt17 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1125980274431291365845598741113268081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((28666211614688824947643448542524462835402081 : Int) * 1125980274431291365845598741113268081 + (320530808183486553796900000000000000 : Int) * 28149506860782284146139968527831702025000000) * (28149506860782284146139968527831702025000000 : Int) = (36679481819275988792565948542524462835402081 : Int) * 28149506860782284146139968527831702025000000 * 1125980274431291365845598741113268081 := rfl
  have hBridge21 : ((q11EdgeS003G039082P08U ^ 2) + (q11EdgeS003G039082Y ^ 2)) = N3.frac (36679481819275988792565948542524462835402081) (28149506860782284146139968527831702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G039082P08LogArgument = N3.frac (36679481819275988792565948542524462835402081) (28149506860782284146139968527831702025000000) := rfl
  have hInt23 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36679481819275988792565948542524462835402081 : Int) * 28149506860782284146139968527831702025000000 = (36679481819275988792565948542524462835402081 : Int) * 28149506860782284146139968527831702025000000 := rfl
  have hBridge26 : ((q11EdgeS003G039082P08U ^ 2) + (q11EdgeS003G039082Y ^ 2)) = q11EdgeS003G039082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G039082P08AtanArgument_exact : q11EdgeS003G039082P08U / q11EdgeS003G039082Y = q11EdgeS003G039082P08AtanArgument := by
  have hBridge1 : q11EdgeS003G039082P08U = N3.frac (5354083639119660310991) (5305610884788130045000) := rfl
  have hBridge2 : q11EdgeS003G039082Y = N3.frac (566154403130000000) (1061122176957626009) := rfl
  have hInt3 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (566154403130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5354083639119660310991 : Int) * 1061122176957626009 * (2830772015650000000000 : Int) = (5354083639119660310991 : Int) * 5305610884788130045000 * (566154403130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G039082P08U / q11EdgeS003G039082Y) = N3.frac (5354083639119660310991) (2830772015650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G039082P08AtanArgument = N3.frac (5354083639119660310991) (2830772015650000000000) := rfl
  have hInt10 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5354083639119660310991 : Int) * 2830772015650000000000 = (5354083639119660310991 : Int) * 2830772015650000000000 := rfl
  have hBridge13 : (q11EdgeS003G039082P08U / q11EdgeS003G039082Y) = q11EdgeS003G039082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G039082P08LogK : Int := 0
def q11EdgeS003G039082P08LogDown : Rat := ((358172498017 : Rat) / 274877906944)
def q11EdgeS003G039082P08LogUp : Rat := ((1432689992069 : Rat) / 1099511627776)
def q11EdgeS003G039082P08LogY : Rat := ((83294591073 : Rat) / 633050404961)
theorem q11EdgeS003G039082P08LogK_exact : logRed q11EdgeS003G039082P08LogArgument = q11EdgeS003G039082P08LogK := by
  have hBridge1 : q11EdgeS003G039082P08LogArgument = N3.frac (36679481819275988792565948542524462835402081) (28149506860782284146139968527831702025000000) := rfl
  have hInt2 : (28149506860782284146139968527831702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5711961180290175421013751207842096713172321 : Int) * 36679481819275988792565948542524462835402081 + (-7442822259765914276211014395077800316910923 : Int) * 28149506860782284146139968527831702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G039082P08LogArgument.num = (36679481819275988792565948542524462835402081 : Int) ∧ q11EdgeS003G039082P08LogArgument.den = (28149506860782284146139968527831702025000000 : Nat) := N3.canonical hInt2 (5711961180290175421013751207842096713172321) (-7442822259765914276211014395077800316910923) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 36679481819275988792565948542524462835402081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (36679481819275988792565948542524462835402081 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 36679481819275988792565948542524462835402081 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 28149506860782284146139968527831702025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (28149506860782284146139968527831702025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 28149506860782284146139968527831702025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36679481819275988792565948542524462835402081 : Int) * 1 * (28149506860782284146139968527831702025000000 : Int) = (36679481819275988792565948542524462835402081 : Int) * 28149506860782284146139968527831702025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G039082P08LogArgument / pow2z (0 : Int)) = N3.frac (36679481819275988792565948542524462835402081) (28149506860782284146139968527831702025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (28149506860782284146139968527831702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28149506860782284146139968527831702024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (36679481819275988792565948542524462835402081 : Int) * 3 ≤ (4 : Int) * 28149506860782284146139968527831702025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2559581985301170206862028483753419593793757 rfl
  have hBridge42 : (q11EdgeS003G039082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (28149506860782284146139968527831702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28149506860782284146139968527831702024999999 rfl
  have hInt45 : (2 : Int) * 28149506860782284146139968527831702025000000 ≤ (36679481819275988792565948542524462835402081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53739431736263398085417908571909984456206243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G039082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G039082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G039082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 36679481819275988792565948542524462835402081 : Int) - (Nat.log2 28149506860782284146139968527831702025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G039082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS003G039082P08LogDown_exact : rdn (q11EdgeS003G039082P08LogArgument / pow2z q11EdgeS003G039082P08LogK) = q11EdgeS003G039082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G039082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G039082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G039082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P08LogArgument = N3.frac (36679481819275988792565948542524462835402081) (28149506860782284146139968527831702025000000) := rfl
  have hInt10 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36679481819275988792565948542524462835402081 : Int) * 1 * (28149506860782284146139968527831702025000000 : Int) = (36679481819275988792565948542524462835402081 : Int) * 28149506860782284146139968527831702025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P08LogArgument / pow2z q11EdgeS003G039082P08LogK) = N3.frac (36679481819275988792565948542524462835402081) (28149506860782284146139968527831702025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (28149506860782284146139968527831702025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1432689992068 : Int) * 28149506860782284146139968527831702025000000 ≤ (36679481819275988792565948542524462835402081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58037497925226863556077016768902067801856 rfl
  have hInt18 : (36679481819275988792565948542524462835402081 : Int) * 1099511627776 < ((1432689992068 : Int)+1) * 28149506860782284146139968527831702025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28091469362857057282583891511062799957198143 rfl
  have hBridge19 : (rdn (q11EdgeS003G039082P08LogArgument / pow2z q11EdgeS003G039082P08LogK)) = N3.frac (1432689992068) 1099511627776 := root129_rdn_cert (1432689992068 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G039082P08LogDown = N3.frac (358172498017) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1432689992068 : Int) * 274877906944 = (358172498017 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G039082P08LogArgument / pow2z q11EdgeS003G039082P08LogK)) = q11EdgeS003G039082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G039082P08LogUp_exact : rup (q11EdgeS003G039082P08LogArgument / pow2z q11EdgeS003G039082P08LogK) = q11EdgeS003G039082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G039082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G039082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G039082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P08LogArgument = N3.frac (36679481819275988792565948542524462835402081) (28149506860782284146139968527831702025000000) := rfl
  have hInt10 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36679481819275988792565948542524462835402081 : Int) * 1 * (28149506860782284146139968527831702025000000 : Int) = (36679481819275988792565948542524462835402081 : Int) * 28149506860782284146139968527831702025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P08LogArgument / pow2z q11EdgeS003G039082P08LogK) = N3.frac (36679481819275988792565948542524462835402081) (28149506860782284146139968527831702025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (28149506860782284146139968527831702025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1432689992069 : Int)-1) * 28149506860782284146139968527831702025000000 < (36679481819275988792565948542524462835402081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58037497925226863556077016768902067801855 rfl
  have hInt18 : (36679481819275988792565948542524462835402081 : Int) * 1099511627776 ≤ (1432689992069 : Int) * 28149506860782284146139968527831702025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28091469362857057282583891511062799957198144 rfl
  have hBridge19 : (rup (q11EdgeS003G039082P08LogArgument / pow2z q11EdgeS003G039082P08LogK)) = N3.frac (1432689992069) 1099511627776 := root129_rup_cert (1432689992069 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G039082P08LogUp = N3.frac (1432689992069) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1432689992069 : Int) * 1099511627776 = (1432689992069 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G039082P08LogArgument / pow2z q11EdgeS003G039082P08LogK)) = q11EdgeS003G039082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G039082P08LogY_exact : logCoordinate q11EdgeS003G039082P08LogDown = q11EdgeS003G039082P08LogY := by
  have hBridge1 : q11EdgeS003G039082P08LogDown = N3.frac (358172498017) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((358172498017 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (83294591073 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G039082P08LogDown - (1 : Rat)) = N3.frac (83294591073) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((358172498017 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (633050404961 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G039082P08LogDown + (1 : Rat)) = N3.frac (633050404961) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (633050404961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (633050404961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83294591073 : Int) * 274877906944 * (633050404961 : Int) = (83294591073 : Int) * 274877906944 * (633050404961 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G039082P08LogDown - (1 : Rat)) / (q11EdgeS003G039082P08LogDown + (1 : Rat))) = N3.frac (83294591073) (633050404961) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G039082P08LogDown = ((q11EdgeS003G039082P08LogDown - (1 : Rat)) / (q11EdgeS003G039082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G039082P08LogDown = N3.frac (83294591073) (633050404961) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G039082P08LogY = N3.frac (83294591073) (633050404961) := rfl
  have hInt23 : (633050404961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (633050404961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83294591073 : Int) * 633050404961 = (83294591073 : Int) * 633050404961 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G039082P08LogDown = q11EdgeS003G039082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G039082P08LogH0 : Rat := ((4002845869374050832552500283893467014318400117971927105276115431593390156986925383882346892828464110033580495910563130892 : Rat) / 3979638639623427602862826134100697402642336619431664032341428521704556579131019752156211736698752789269961286123453016385)
def q11EdgeS003G039082P08LogH1 : Rat := ((10034851631373528921564381200041546814978016386151415012109383505815336452839635789557281298399649 : Rat) / 29791221584501907406931299193740396937504661541100287685285474937975674382181547524363127042055555)
def q11EdgeS003G039082P08LogH2 : Rat := ((5017997675050399830716776755946082592121189193734943504560294508542770272 : Rat) / 24779382246761351984781813079051795162027293019067045438804142495216897985)
def q11EdgeS003G039082P08LogH3 : Rat := ((1790755983482709167454040975306338279646975205815 : Rat) / 12366417055899543156443579309543304624767676074957)
def q11EdgeS003G039082P08LogH4 : Rat := ((4470722867552311649148692 : Rat) / 39674528706907323247740579)
def q11EdgeS003G039082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G039082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G039082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G039082P08LogP1 : Rat := ((6937988902018291291329 : Rat) / 400752815221286093411521)
def q11EdgeS003G039082P08LogP2 : Rat := ((48135690004528975156488036232854482350586241 : Rat) / 160602818907786274759007523500562397724255533441)
def q11EdgeS003G039082P08LogP3 : Rat := ((333964883042414823302342981493327412364560462269835443648070004289 : Rat) / 64362031809769745415017696309225441979291670179394923217673097390173761)
def q11EdgeS003G039082P08LogP4 : Rat := ((2317044652212110688321330817594988187360470972505249929566968556184831211675036378510081 : Rat) / 25793265441127192560113678955619391287882823845108474186394350595649934530027313873907469300481)
def q11EdgeS003G039082P08LogP5 : Rat := ((16075630082528455444324887423246694554677659968799895158168650984036988560021174477012653429597063006534387649 : Rat) / 10336723739281630137306041906755058188681393816705620863224489666765082023716934421184965549866890361740159184736241601)
def q11EdgeS003G039082P08LogP6 : Rat := ((111532543105533812005064312116349486284121170467999225864314955104402725116191812492782631112884439128630405860663160513144478395521 : Rat) / 4142471138681812570253994260308480359177286516239082347617445047701267068242780394469957655270433214573836138086762949862877002251197772885121)
theorem q11EdgeS003G039082P08LogH6_exact : hsum (q11EdgeS003G039082P08LogY ^ 2) 6 0 = q11EdgeS003G039082P08LogH6 := by
  have hBridge1 : q11EdgeS003G039082P08LogY = N3.frac (83294591073) (633050404961) := rfl
  have hInt2 : (633050404961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (633050404961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (400752815221286093411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83294591073 : Int) * (83294591073 : Int) * (400752815221286093411521 : Int) = (6937988902018291291329 : Int) * 633050404961 * 633050404961 := rfl
  have hBridge6 : (q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogY) = N3.frac (6937988902018291291329) (400752815221286093411521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P08LogY ^ 2) = (q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogY) := pow_two q11EdgeS003G039082P08LogY
  have hBridge8 : (q11EdgeS003G039082P08LogY ^ 2) = N3.frac (6937988902018291291329) (400752815221286093411521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G039082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G039082P08LogH5_exact : hsum (q11EdgeS003G039082P08LogY ^ 2) 5 1 = q11EdgeS003G039082P08LogH5 := by
  have hBridge1 : q11EdgeS003G039082P08LogY = N3.frac (83294591073) (633050404961) := rfl
  have hInt2 : (633050404961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (633050404961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (400752815221286093411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83294591073 : Int) * (83294591073 : Int) * (400752815221286093411521 : Int) = (6937988902018291291329 : Int) * 633050404961 * 633050404961 := rfl
  have hBridge6 : (q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogY) = N3.frac (6937988902018291291329) (400752815221286093411521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P08LogY ^ 2) = (q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogY) := pow_two q11EdgeS003G039082P08LogY
  have hBridge8 : (q11EdgeS003G039082P08LogY ^ 2) = N3.frac (6937988902018291291329) (400752815221286093411521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (400752815221286093411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6937988902018291291329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 400752815221286093411521 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G039082P08LogY ^ 2) * q11EdgeS003G039082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G039082P08LogY ^ 2) * q11EdgeS003G039082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G039082P08LogY ^ 2) * q11EdgeS003G039082P08LogH6)) = q11EdgeS003G039082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P08LogY ^ 2) 5 0 q11EdgeS003G039082P08LogH6 q11EdgeS003G039082P08LogH5 q11EdgeS003G039082P08LogH6_exact hBridge32
theorem q11EdgeS003G039082P08LogH4_exact : hsum (q11EdgeS003G039082P08LogY ^ 2) 4 2 = q11EdgeS003G039082P08LogH4 := by
  have hBridge1 : q11EdgeS003G039082P08LogY = N3.frac (83294591073) (633050404961) := rfl
  have hInt2 : (633050404961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (633050404961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (400752815221286093411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83294591073 : Int) * (83294591073 : Int) * (400752815221286093411521 : Int) = (6937988902018291291329 : Int) * 633050404961 * 633050404961 := rfl
  have hBridge6 : (q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogY) = N3.frac (6937988902018291291329) (400752815221286093411521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P08LogY ^ 2) = (q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogY) := pow_two q11EdgeS003G039082P08LogY
  have hBridge8 : (q11EdgeS003G039082P08LogY ^ 2) = N3.frac (6937988902018291291329) (400752815221286093411521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P08LogH4 = N3.frac (4470722867552311649148692) (39674528706907323247740579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (400752815221286093411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4408280967434147027526731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6937988902018291291329 : Int) * (1 : Int) * (4408280967434147027526731 : Int) = (6937988902018291291329 : Int) * 400752815221286093411521 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G039082P08LogY ^ 2) * q11EdgeS003G039082P08LogH5) = N3.frac (6937988902018291291329) (4408280967434147027526731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4408280967434147027526731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39674528706907323247740579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4408280967434147027526731 + (6937988902018291291329 : Int) * 9) * (39674528706907323247740579 : Int) = (4470722867552311649148692 : Int) * 9 * 4408280967434147027526731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G039082P08LogY ^ 2) * q11EdgeS003G039082P08LogH5)) = N3.frac (4470722867552311649148692) (39674528706907323247740579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39674528706907323247740579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39674528706907323247740579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4470722867552311649148692 : Int) * 39674528706907323247740579 = (4470722867552311649148692 : Int) * 39674528706907323247740579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G039082P08LogY ^ 2) * q11EdgeS003G039082P08LogH5)) = q11EdgeS003G039082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P08LogY ^ 2) 4 1 q11EdgeS003G039082P08LogH5 q11EdgeS003G039082P08LogH4 q11EdgeS003G039082P08LogH5_exact hBridge32
theorem q11EdgeS003G039082P08LogH3_exact : hsum (q11EdgeS003G039082P08LogY ^ 2) 3 3 = q11EdgeS003G039082P08LogH3 := by
  have hBridge1 : q11EdgeS003G039082P08LogY = N3.frac (83294591073) (633050404961) := rfl
  have hInt2 : (633050404961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (633050404961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (400752815221286093411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83294591073 : Int) * (83294591073 : Int) * (400752815221286093411521 : Int) = (6937988902018291291329 : Int) * 633050404961 * 633050404961 := rfl
  have hBridge6 : (q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogY) = N3.frac (6937988902018291291329) (400752815221286093411521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P08LogY ^ 2) = (q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogY) := pow_two q11EdgeS003G039082P08LogY
  have hBridge8 : (q11EdgeS003G039082P08LogY ^ 2) = N3.frac (6937988902018291291329) (400752815221286093411521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P08LogH3 = N3.frac (1790755983482709167454040975306338279646975205815) (12366417055899543156443579309543304624767676074957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P08LogH4 = N3.frac (4470722867552311649148692) (39674528706907323247740579) := rfl
  have hInt19 : (400752815221286093411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39674528706907323247740579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1766631007985649022349082758506186374966810867851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6937988902018291291329 : Int) * (4470722867552311649148692 : Int) * (1766631007985649022349082758506186374966810867851 : Int) = (3446425071008592157851173828593129240023476852 : Int) * 400752815221286093411521 * 39674528706907323247740579 := rfl
  have hBridge23 : ((q11EdgeS003G039082P08LogY ^ 2) * q11EdgeS003G039082P08LogH4) = N3.frac (3446425071008592157851173828593129240023476852) (1766631007985649022349082758506186374966810867851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1766631007985649022349082758506186374966810867851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12366417055899543156443579309543304624767676074957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1766631007985649022349082758506186374966810867851 + (3446425071008592157851173828593129240023476852 : Int) * 7) * (12366417055899543156443579309543304624767676074957 : Int) = (1790755983482709167454040975306338279646975205815 : Int) * 7 * 1766631007985649022349082758506186374966810867851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G039082P08LogY ^ 2) * q11EdgeS003G039082P08LogH4)) = N3.frac (1790755983482709167454040975306338279646975205815) (12366417055899543156443579309543304624767676074957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12366417055899543156443579309543304624767676074957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12366417055899543156443579309543304624767676074957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1790755983482709167454040975306338279646975205815 : Int) * 12366417055899543156443579309543304624767676074957 = (1790755983482709167454040975306338279646975205815 : Int) * 12366417055899543156443579309543304624767676074957 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G039082P08LogY ^ 2) * q11EdgeS003G039082P08LogH4)) = q11EdgeS003G039082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P08LogY ^ 2) 3 2 q11EdgeS003G039082P08LogH4 q11EdgeS003G039082P08LogH3 q11EdgeS003G039082P08LogH4_exact hBridge32
theorem q11EdgeS003G039082P08LogH2_exact : hsum (q11EdgeS003G039082P08LogY ^ 2) 2 4 = q11EdgeS003G039082P08LogH2 := by
  have hBridge1 : q11EdgeS003G039082P08LogY = N3.frac (83294591073) (633050404961) := rfl
  have hInt2 : (633050404961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (633050404961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (400752815221286093411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83294591073 : Int) * (83294591073 : Int) * (400752815221286093411521 : Int) = (6937988902018291291329 : Int) * 633050404961 * 633050404961 := rfl
  have hBridge6 : (q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogY) = N3.frac (6937988902018291291329) (400752815221286093411521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P08LogY ^ 2) = (q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogY) := pow_two q11EdgeS003G039082P08LogY
  have hBridge8 : (q11EdgeS003G039082P08LogY ^ 2) = N3.frac (6937988902018291291329) (400752815221286093411521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P08LogH2 = N3.frac (5017997675050399830716776755946082592121189193734943504560294508542770272) (24779382246761351984781813079051795162027293019067045438804142495216897985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P08LogH3 = N3.frac (1790755983482709167454040975306338279646975205815) (12366417055899543156443579309543304624767676074957) := rfl
  have hInt19 : (400752815221286093411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12366417055899543156443579309543304624767676074957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4955876449352270396956362615810359032405458603813409087760828499043379597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6937988902018291291329 : Int) * (1790755983482709167454040975306338279646975205815 : Int) * (4955876449352270396956362615810359032405458603813409087760828499043379597 : Int) = (12424245139625886752082828027144711943146117984306883359893201899878135 : Int) * 400752815221286093411521 * 12366417055899543156443579309543304624767676074957 := rfl
  have hBridge23 : ((q11EdgeS003G039082P08LogY ^ 2) * q11EdgeS003G039082P08LogH3) = N3.frac (12424245139625886752082828027144711943146117984306883359893201899878135) (4955876449352270396956362615810359032405458603813409087760828499043379597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4955876449352270396956362615810359032405458603813409087760828499043379597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24779382246761351984781813079051795162027293019067045438804142495216897985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4955876449352270396956362615810359032405458603813409087760828499043379597 + (12424245139625886752082828027144711943146117984306883359893201899878135 : Int) * 5) * (24779382246761351984781813079051795162027293019067045438804142495216897985 : Int) = (5017997675050399830716776755946082592121189193734943504560294508542770272 : Int) * 5 * 4955876449352270396956362615810359032405458603813409087760828499043379597 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G039082P08LogY ^ 2) * q11EdgeS003G039082P08LogH3)) = N3.frac (5017997675050399830716776755946082592121189193734943504560294508542770272) (24779382246761351984781813079051795162027293019067045438804142495216897985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24779382246761351984781813079051795162027293019067045438804142495216897985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24779382246761351984781813079051795162027293019067045438804142495216897985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5017997675050399830716776755946082592121189193734943504560294508542770272 : Int) * 24779382246761351984781813079051795162027293019067045438804142495216897985 = (5017997675050399830716776755946082592121189193734943504560294508542770272 : Int) * 24779382246761351984781813079051795162027293019067045438804142495216897985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G039082P08LogY ^ 2) * q11EdgeS003G039082P08LogH3)) = q11EdgeS003G039082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P08LogY ^ 2) 2 3 q11EdgeS003G039082P08LogH3 q11EdgeS003G039082P08LogH2 q11EdgeS003G039082P08LogH3_exact hBridge32
theorem q11EdgeS003G039082P08LogH1_exact : hsum (q11EdgeS003G039082P08LogY ^ 2) 1 5 = q11EdgeS003G039082P08LogH1 := by
  have hBridge1 : q11EdgeS003G039082P08LogY = N3.frac (83294591073) (633050404961) := rfl
  have hInt2 : (633050404961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (633050404961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (400752815221286093411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83294591073 : Int) * (83294591073 : Int) * (400752815221286093411521 : Int) = (6937988902018291291329 : Int) * 633050404961 * 633050404961 := rfl
  have hBridge6 : (q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogY) = N3.frac (6937988902018291291329) (400752815221286093411521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P08LogY ^ 2) = (q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogY) := pow_two q11EdgeS003G039082P08LogY
  have hBridge8 : (q11EdgeS003G039082P08LogY ^ 2) = N3.frac (6937988902018291291329) (400752815221286093411521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P08LogH1 = N3.frac (10034851631373528921564381200041546814978016386151415012109383505815336452839635789557281298399649) (29791221584501907406931299193740396937504661541100287685285474937975674382181547524363127042055555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P08LogH2 = N3.frac (5017997675050399830716776755946082592121189193734943504560294508542770272) (24779382246761351984781813079051795162027293019067045438804142495216897985) := rfl
  have hInt19 : (400752815221286093411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24779382246761351984781813079051795162027293019067045438804142495216897985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9930407194833969135643766397913465645834887180366762561761824979325224794060515841454375680685185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6937988902018291291329 : Int) * (5017997675050399830716776755946082592121189193734943504560294508542770272 : Int) * (9930407194833969135643766397913465645834887180366762561761824979325224794060515841454375680685185 : Int) = (34814812179853261973538267376027056381043068594884150115852842163370552926373316034301872571488 : Int) * 400752815221286093411521 * 24779382246761351984781813079051795162027293019067045438804142495216897985 := rfl
  have hBridge23 : ((q11EdgeS003G039082P08LogY ^ 2) * q11EdgeS003G039082P08LogH2) = N3.frac (34814812179853261973538267376027056381043068594884150115852842163370552926373316034301872571488) (9930407194833969135643766397913465645834887180366762561761824979325224794060515841454375680685185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9930407194833969135643766397913465645834887180366762561761824979325224794060515841454375680685185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29791221584501907406931299193740396937504661541100287685285474937975674382181547524363127042055555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9930407194833969135643766397913465645834887180366762561761824979325224794060515841454375680685185 + (34814812179853261973538267376027056381043068594884150115852842163370552926373316034301872571488 : Int) * 3) * (29791221584501907406931299193740396937504661541100287685285474937975674382181547524363127042055555 : Int) = (10034851631373528921564381200041546814978016386151415012109383505815336452839635789557281298399649 : Int) * 3 * 9930407194833969135643766397913465645834887180366762561761824979325224794060515841454375680685185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G039082P08LogY ^ 2) * q11EdgeS003G039082P08LogH2)) = N3.frac (10034851631373528921564381200041546814978016386151415012109383505815336452839635789557281298399649) (29791221584501907406931299193740396937504661541100287685285474937975674382181547524363127042055555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29791221584501907406931299193740396937504661541100287685285474937975674382181547524363127042055555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29791221584501907406931299193740396937504661541100287685285474937975674382181547524363127042055555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10034851631373528921564381200041546814978016386151415012109383505815336452839635789557281298399649 : Int) * 29791221584501907406931299193740396937504661541100287685285474937975674382181547524363127042055555 = (10034851631373528921564381200041546814978016386151415012109383505815336452839635789557281298399649 : Int) * 29791221584501907406931299193740396937504661541100287685285474937975674382181547524363127042055555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G039082P08LogY ^ 2) * q11EdgeS003G039082P08LogH2)) = q11EdgeS003G039082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P08LogY ^ 2) 1 4 q11EdgeS003G039082P08LogH2 q11EdgeS003G039082P08LogH1 q11EdgeS003G039082P08LogH2_exact hBridge32
theorem q11EdgeS003G039082P08LogH0_exact : hsum (q11EdgeS003G039082P08LogY ^ 2) 0 6 = q11EdgeS003G039082P08LogH0 := by
  have hBridge1 : q11EdgeS003G039082P08LogY = N3.frac (83294591073) (633050404961) := rfl
  have hInt2 : (633050404961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (633050404961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (400752815221286093411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83294591073 : Int) * (83294591073 : Int) * (400752815221286093411521 : Int) = (6937988902018291291329 : Int) * 633050404961 * 633050404961 := rfl
  have hBridge6 : (q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogY) = N3.frac (6937988902018291291329) (400752815221286093411521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P08LogY ^ 2) = (q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogY) := pow_two q11EdgeS003G039082P08LogY
  have hBridge8 : (q11EdgeS003G039082P08LogY ^ 2) = N3.frac (6937988902018291291329) (400752815221286093411521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P08LogH0 = N3.frac (4002845869374050832552500283893467014318400117971927105276115431593390156986925383882346892828464110033580495910563130892) (3979638639623427602862826134100697402642336619431664032341428521704556579131019752156211736698752789269961286123453016385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P08LogH1 = N3.frac (10034851631373528921564381200041546814978016386151415012109383505815336452839635789557281298399649) (29791221584501907406931299193740396937504661541100287685285474937975674382181547524363127042055555) := rfl
  have hInt19 : (400752815221286093411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29791221584501907406931299193740396937504661541100287685285474937975674382181547524363127042055555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3979638639623427602862826134100697402642336619431664032341428521704556579131019752156211736698752789269961286123453016385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6937988902018291291329 : Int) * (10034851631373528921564381200041546814978016386151415012109383505815336452839635789557281298399649 : Int) * (3979638639623427602862826134100697402642336619431664032341428521704556579131019752156211736698752789269961286123453016385 : Int) = (23207229750623229689674149792769611676063498540263072934686909888833577855905631726135156129711320763619209787110114507 : Int) * 400752815221286093411521 * 29791221584501907406931299193740396937504661541100287685285474937975674382181547524363127042055555 := rfl
  have hBridge23 : ((q11EdgeS003G039082P08LogY ^ 2) * q11EdgeS003G039082P08LogH1) = N3.frac (23207229750623229689674149792769611676063498540263072934686909888833577855905631726135156129711320763619209787110114507) (3979638639623427602862826134100697402642336619431664032341428521704556579131019752156211736698752789269961286123453016385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3979638639623427602862826134100697402642336619431664032341428521704556579131019752156211736698752789269961286123453016385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3979638639623427602862826134100697402642336619431664032341428521704556579131019752156211736698752789269961286123453016385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3979638639623427602862826134100697402642336619431664032341428521704556579131019752156211736698752789269961286123453016385 + (23207229750623229689674149792769611676063498540263072934686909888833577855905631726135156129711320763619209787110114507 : Int) * 1) * (3979638639623427602862826134100697402642336619431664032341428521704556579131019752156211736698752789269961286123453016385 : Int) = (4002845869374050832552500283893467014318400117971927105276115431593390156986925383882346892828464110033580495910563130892 : Int) * 1 * 3979638639623427602862826134100697402642336619431664032341428521704556579131019752156211736698752789269961286123453016385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G039082P08LogY ^ 2) * q11EdgeS003G039082P08LogH1)) = N3.frac (4002845869374050832552500283893467014318400117971927105276115431593390156986925383882346892828464110033580495910563130892) (3979638639623427602862826134100697402642336619431664032341428521704556579131019752156211736698752789269961286123453016385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3979638639623427602862826134100697402642336619431664032341428521704556579131019752156211736698752789269961286123453016385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3979638639623427602862826134100697402642336619431664032341428521704556579131019752156211736698752789269961286123453016385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4002845869374050832552500283893467014318400117971927105276115431593390156986925383882346892828464110033580495910563130892 : Int) * 3979638639623427602862826134100697402642336619431664032341428521704556579131019752156211736698752789269961286123453016385 = (4002845869374050832552500283893467014318400117971927105276115431593390156986925383882346892828464110033580495910563130892 : Int) * 3979638639623427602862826134100697402642336619431664032341428521704556579131019752156211736698752789269961286123453016385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G039082P08LogY ^ 2) * q11EdgeS003G039082P08LogH1)) = q11EdgeS003G039082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P08LogY ^ 2) 0 5 q11EdgeS003G039082P08LogH1 q11EdgeS003G039082P08LogH0 q11EdgeS003G039082P08LogH1_exact hBridge32
theorem q11EdgeS003G039082P08LogP0_exact : (q11EdgeS003G039082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G039082P08LogP0 := by
  have hBridge1 : q11EdgeS003G039082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G039082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G039082P08LogP1_exact : (q11EdgeS003G039082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G039082P08LogP1 := by
  have hBridge1 : q11EdgeS003G039082P08LogP1 = N3.frac (6937988902018291291329) (400752815221286093411521) := rfl
  have hBridge2 : q11EdgeS003G039082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G039082P08LogY = N3.frac (83294591073) (633050404961) := rfl
  have hInt4 : (633050404961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (633050404961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (400752815221286093411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (83294591073 : Int) * (83294591073 : Int) * (400752815221286093411521 : Int) = (6937988902018291291329 : Int) * 633050404961 * 633050404961 := rfl
  have hBridge8 : (q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogY) = N3.frac (6937988902018291291329) (400752815221286093411521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P08LogY ^ 2) = (q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogY) := pow_two q11EdgeS003G039082P08LogY
  have hBridge10 : (q11EdgeS003G039082P08LogY ^ 2) = N3.frac (6937988902018291291329) (400752815221286093411521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (400752815221286093411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (400752815221286093411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (6937988902018291291329 : Int) * (400752815221286093411521 : Int) = (6937988902018291291329 : Int) * 1 * 400752815221286093411521 := rfl
  have hBridge15 : (q11EdgeS003G039082P08LogP0 * (q11EdgeS003G039082P08LogY ^ 2)) = N3.frac (6937988902018291291329) (400752815221286093411521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (400752815221286093411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (400752815221286093411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6937988902018291291329 : Int) * 400752815221286093411521 = (6937988902018291291329 : Int) * 400752815221286093411521 := rfl
  have hBridge19 : (q11EdgeS003G039082P08LogP0 * (q11EdgeS003G039082P08LogY ^ 2)) = q11EdgeS003G039082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P08LogY ^ 2) 0 q11EdgeS003G039082P08LogP0 q11EdgeS003G039082P08LogP1 q11EdgeS003G039082P08LogP0_exact hBridge19
theorem q11EdgeS003G039082P08LogP2_exact : (q11EdgeS003G039082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G039082P08LogP2 := by
  have hBridge1 : q11EdgeS003G039082P08LogP2 = N3.frac (48135690004528975156488036232854482350586241) (160602818907786274759007523500562397724255533441) := rfl
  have hBridge2 : q11EdgeS003G039082P08LogP1 = N3.frac (6937988902018291291329) (400752815221286093411521) := rfl
  have hBridge3 : q11EdgeS003G039082P08LogY = N3.frac (83294591073) (633050404961) := rfl
  have hInt4 : (633050404961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (633050404961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (400752815221286093411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (83294591073 : Int) * (83294591073 : Int) * (400752815221286093411521 : Int) = (6937988902018291291329 : Int) * 633050404961 * 633050404961 := rfl
  have hBridge8 : (q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogY) = N3.frac (6937988902018291291329) (400752815221286093411521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P08LogY ^ 2) = (q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogY) := pow_two q11EdgeS003G039082P08LogY
  have hBridge10 : (q11EdgeS003G039082P08LogY ^ 2) = N3.frac (6937988902018291291329) (400752815221286093411521) := hBridge9.trans hBridge8
  have hInt11 : (400752815221286093411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (400752815221286093411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (160602818907786274759007523500562397724255533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6937988902018291291329 : Int) * (6937988902018291291329 : Int) * (160602818907786274759007523500562397724255533441 : Int) = (48135690004528975156488036232854482350586241 : Int) * 400752815221286093411521 * 400752815221286093411521 := rfl
  have hBridge15 : (q11EdgeS003G039082P08LogP1 * (q11EdgeS003G039082P08LogY ^ 2)) = N3.frac (48135690004528975156488036232854482350586241) (160602818907786274759007523500562397724255533441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (160602818907786274759007523500562397724255533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (160602818907786274759007523500562397724255533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48135690004528975156488036232854482350586241 : Int) * 160602818907786274759007523500562397724255533441 = (48135690004528975156488036232854482350586241 : Int) * 160602818907786274759007523500562397724255533441 := rfl
  have hBridge19 : (q11EdgeS003G039082P08LogP1 * (q11EdgeS003G039082P08LogY ^ 2)) = q11EdgeS003G039082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P08LogY ^ 2) 1 q11EdgeS003G039082P08LogP1 q11EdgeS003G039082P08LogP2 q11EdgeS003G039082P08LogP1_exact hBridge19
theorem q11EdgeS003G039082P08LogP3_exact : (q11EdgeS003G039082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G039082P08LogP3 := by
  have hBridge1 : q11EdgeS003G039082P08LogP3 = N3.frac (333964883042414823302342981493327412364560462269835443648070004289) (64362031809769745415017696309225441979291670179394923217673097390173761) := rfl
  have hBridge2 : q11EdgeS003G039082P08LogP2 = N3.frac (48135690004528975156488036232854482350586241) (160602818907786274759007523500562397724255533441) := rfl
  have hBridge3 : q11EdgeS003G039082P08LogY = N3.frac (83294591073) (633050404961) := rfl
  have hInt4 : (633050404961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (633050404961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (400752815221286093411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (83294591073 : Int) * (83294591073 : Int) * (400752815221286093411521 : Int) = (6937988902018291291329 : Int) * 633050404961 * 633050404961 := rfl
  have hBridge8 : (q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogY) = N3.frac (6937988902018291291329) (400752815221286093411521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P08LogY ^ 2) = (q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogY) := pow_two q11EdgeS003G039082P08LogY
  have hBridge10 : (q11EdgeS003G039082P08LogY ^ 2) = N3.frac (6937988902018291291329) (400752815221286093411521) := hBridge9.trans hBridge8
  have hInt11 : (160602818907786274759007523500562397724255533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (400752815221286093411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64362031809769745415017696309225441979291670179394923217673097390173761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48135690004528975156488036232854482350586241 : Int) * (6937988902018291291329 : Int) * (64362031809769745415017696309225441979291670179394923217673097390173761 : Int) = (333964883042414823302342981493327412364560462269835443648070004289 : Int) * 160602818907786274759007523500562397724255533441 * 400752815221286093411521 := rfl
  have hBridge15 : (q11EdgeS003G039082P08LogP2 * (q11EdgeS003G039082P08LogY ^ 2)) = N3.frac (333964883042414823302342981493327412364560462269835443648070004289) (64362031809769745415017696309225441979291670179394923217673097390173761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64362031809769745415017696309225441979291670179394923217673097390173761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (64362031809769745415017696309225441979291670179394923217673097390173761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (333964883042414823302342981493327412364560462269835443648070004289 : Int) * 64362031809769745415017696309225441979291670179394923217673097390173761 = (333964883042414823302342981493327412364560462269835443648070004289 : Int) * 64362031809769745415017696309225441979291670179394923217673097390173761 := rfl
  have hBridge19 : (q11EdgeS003G039082P08LogP2 * (q11EdgeS003G039082P08LogY ^ 2)) = q11EdgeS003G039082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P08LogY ^ 2) 2 q11EdgeS003G039082P08LogP2 q11EdgeS003G039082P08LogP3 q11EdgeS003G039082P08LogP2_exact hBridge19
theorem q11EdgeS003G039082P08LogP4_exact : (q11EdgeS003G039082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G039082P08LogP4 := by
  have hBridge1 : q11EdgeS003G039082P08LogP4 = N3.frac (2317044652212110688321330817594988187360470972505249929566968556184831211675036378510081) (25793265441127192560113678955619391287882823845108474186394350595649934530027313873907469300481) := rfl
  have hBridge2 : q11EdgeS003G039082P08LogP3 = N3.frac (333964883042414823302342981493327412364560462269835443648070004289) (64362031809769745415017696309225441979291670179394923217673097390173761) := rfl
  have hBridge3 : q11EdgeS003G039082P08LogY = N3.frac (83294591073) (633050404961) := rfl
  have hInt4 : (633050404961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (633050404961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (400752815221286093411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (83294591073 : Int) * (83294591073 : Int) * (400752815221286093411521 : Int) = (6937988902018291291329 : Int) * 633050404961 * 633050404961 := rfl
  have hBridge8 : (q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogY) = N3.frac (6937988902018291291329) (400752815221286093411521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P08LogY ^ 2) = (q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogY) := pow_two q11EdgeS003G039082P08LogY
  have hBridge10 : (q11EdgeS003G039082P08LogY ^ 2) = N3.frac (6937988902018291291329) (400752815221286093411521) := hBridge9.trans hBridge8
  have hInt11 : (64362031809769745415017696309225441979291670179394923217673097390173761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (400752815221286093411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25793265441127192560113678955619391287882823845108474186394350595649934530027313873907469300481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (333964883042414823302342981493327412364560462269835443648070004289 : Int) * (6937988902018291291329 : Int) * (25793265441127192560113678955619391287882823845108474186394350595649934530027313873907469300481 : Int) = (2317044652212110688321330817594988187360470972505249929566968556184831211675036378510081 : Int) * 64362031809769745415017696309225441979291670179394923217673097390173761 * 400752815221286093411521 := rfl
  have hBridge15 : (q11EdgeS003G039082P08LogP3 * (q11EdgeS003G039082P08LogY ^ 2)) = N3.frac (2317044652212110688321330817594988187360470972505249929566968556184831211675036378510081) (25793265441127192560113678955619391287882823845108474186394350595649934530027313873907469300481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25793265441127192560113678955619391287882823845108474186394350595649934530027313873907469300481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25793265441127192560113678955619391287882823845108474186394350595649934530027313873907469300481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2317044652212110688321330817594988187360470972505249929566968556184831211675036378510081 : Int) * 25793265441127192560113678955619391287882823845108474186394350595649934530027313873907469300481 = (2317044652212110688321330817594988187360470972505249929566968556184831211675036378510081 : Int) * 25793265441127192560113678955619391287882823845108474186394350595649934530027313873907469300481 := rfl
  have hBridge19 : (q11EdgeS003G039082P08LogP3 * (q11EdgeS003G039082P08LogY ^ 2)) = q11EdgeS003G039082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P08LogY ^ 2) 3 q11EdgeS003G039082P08LogP3 q11EdgeS003G039082P08LogP4 q11EdgeS003G039082P08LogP3_exact hBridge19
theorem q11EdgeS003G039082P08LogP5_exact : (q11EdgeS003G039082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G039082P08LogP5 := by
  have hBridge1 : q11EdgeS003G039082P08LogP5 = N3.frac (16075630082528455444324887423246694554677659968799895158168650984036988560021174477012653429597063006534387649) (10336723739281630137306041906755058188681393816705620863224489666765082023716934421184965549866890361740159184736241601) := rfl
  have hBridge2 : q11EdgeS003G039082P08LogP4 = N3.frac (2317044652212110688321330817594988187360470972505249929566968556184831211675036378510081) (25793265441127192560113678955619391287882823845108474186394350595649934530027313873907469300481) := rfl
  have hBridge3 : q11EdgeS003G039082P08LogY = N3.frac (83294591073) (633050404961) := rfl
  have hInt4 : (633050404961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (633050404961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (400752815221286093411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (83294591073 : Int) * (83294591073 : Int) * (400752815221286093411521 : Int) = (6937988902018291291329 : Int) * 633050404961 * 633050404961 := rfl
  have hBridge8 : (q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogY) = N3.frac (6937988902018291291329) (400752815221286093411521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P08LogY ^ 2) = (q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogY) := pow_two q11EdgeS003G039082P08LogY
  have hBridge10 : (q11EdgeS003G039082P08LogY ^ 2) = N3.frac (6937988902018291291329) (400752815221286093411521) := hBridge9.trans hBridge8
  have hInt11 : (25793265441127192560113678955619391287882823845108474186394350595649934530027313873907469300481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (400752815221286093411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10336723739281630137306041906755058188681393816705620863224489666765082023716934421184965549866890361740159184736241601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2317044652212110688321330817594988187360470972505249929566968556184831211675036378510081 : Int) * (6937988902018291291329 : Int) * (10336723739281630137306041906755058188681393816705620863224489666765082023716934421184965549866890361740159184736241601 : Int) = (16075630082528455444324887423246694554677659968799895158168650984036988560021174477012653429597063006534387649 : Int) * 25793265441127192560113678955619391287882823845108474186394350595649934530027313873907469300481 * 400752815221286093411521 := rfl
  have hBridge15 : (q11EdgeS003G039082P08LogP4 * (q11EdgeS003G039082P08LogY ^ 2)) = N3.frac (16075630082528455444324887423246694554677659968799895158168650984036988560021174477012653429597063006534387649) (10336723739281630137306041906755058188681393816705620863224489666765082023716934421184965549866890361740159184736241601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10336723739281630137306041906755058188681393816705620863224489666765082023716934421184965549866890361740159184736241601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10336723739281630137306041906755058188681393816705620863224489666765082023716934421184965549866890361740159184736241601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16075630082528455444324887423246694554677659968799895158168650984036988560021174477012653429597063006534387649 : Int) * 10336723739281630137306041906755058188681393816705620863224489666765082023716934421184965549866890361740159184736241601 = (16075630082528455444324887423246694554677659968799895158168650984036988560021174477012653429597063006534387649 : Int) * 10336723739281630137306041906755058188681393816705620863224489666765082023716934421184965549866890361740159184736241601 := rfl
  have hBridge19 : (q11EdgeS003G039082P08LogP4 * (q11EdgeS003G039082P08LogY ^ 2)) = q11EdgeS003G039082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P08LogY ^ 2) 4 q11EdgeS003G039082P08LogP4 q11EdgeS003G039082P08LogP5 q11EdgeS003G039082P08LogP4_exact hBridge19
theorem q11EdgeS003G039082P08LogP6_exact : (q11EdgeS003G039082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G039082P08LogP6 := by
  have hBridge1 : q11EdgeS003G039082P08LogP6 = N3.frac (111532543105533812005064312116349486284121170467999225864314955104402725116191812492782631112884439128630405860663160513144478395521) (4142471138681812570253994260308480359177286516239082347617445047701267068242780394469957655270433214573836138086762949862877002251197772885121) := rfl
  have hBridge2 : q11EdgeS003G039082P08LogP5 = N3.frac (16075630082528455444324887423246694554677659968799895158168650984036988560021174477012653429597063006534387649) (10336723739281630137306041906755058188681393816705620863224489666765082023716934421184965549866890361740159184736241601) := rfl
  have hBridge3 : q11EdgeS003G039082P08LogY = N3.frac (83294591073) (633050404961) := rfl
  have hInt4 : (633050404961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (633050404961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (400752815221286093411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (83294591073 : Int) * (83294591073 : Int) * (400752815221286093411521 : Int) = (6937988902018291291329 : Int) * 633050404961 * 633050404961 := rfl
  have hBridge8 : (q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogY) = N3.frac (6937988902018291291329) (400752815221286093411521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P08LogY ^ 2) = (q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogY) := pow_two q11EdgeS003G039082P08LogY
  have hBridge10 : (q11EdgeS003G039082P08LogY ^ 2) = N3.frac (6937988902018291291329) (400752815221286093411521) := hBridge9.trans hBridge8
  have hInt11 : (10336723739281630137306041906755058188681393816705620863224489666765082023716934421184965549866890361740159184736241601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (400752815221286093411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4142471138681812570253994260308480359177286516239082347617445047701267068242780394469957655270433214573836138086762949862877002251197772885121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16075630082528455444324887423246694554677659968799895158168650984036988560021174477012653429597063006534387649 : Int) * (6937988902018291291329 : Int) * (4142471138681812570253994260308480359177286516239082347617445047701267068242780394469957655270433214573836138086762949862877002251197772885121 : Int) = (111532543105533812005064312116349486284121170467999225864314955104402725116191812492782631112884439128630405860663160513144478395521 : Int) * 10336723739281630137306041906755058188681393816705620863224489666765082023716934421184965549866890361740159184736241601 * 400752815221286093411521 := rfl
  have hBridge15 : (q11EdgeS003G039082P08LogP5 * (q11EdgeS003G039082P08LogY ^ 2)) = N3.frac (111532543105533812005064312116349486284121170467999225864314955104402725116191812492782631112884439128630405860663160513144478395521) (4142471138681812570253994260308480359177286516239082347617445047701267068242780394469957655270433214573836138086762949862877002251197772885121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4142471138681812570253994260308480359177286516239082347617445047701267068242780394469957655270433214573836138086762949862877002251197772885121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4142471138681812570253994260308480359177286516239082347617445047701267068242780394469957655270433214573836138086762949862877002251197772885121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (111532543105533812005064312116349486284121170467999225864314955104402725116191812492782631112884439128630405860663160513144478395521 : Int) * 4142471138681812570253994260308480359177286516239082347617445047701267068242780394469957655270433214573836138086762949862877002251197772885121 = (111532543105533812005064312116349486284121170467999225864314955104402725116191812492782631112884439128630405860663160513144478395521 : Int) * 4142471138681812570253994260308480359177286516239082347617445047701267068242780394469957655270433214573836138086762949862877002251197772885121 := rfl
  have hBridge19 : (q11EdgeS003G039082P08LogP5 * (q11EdgeS003G039082P08LogY ^ 2)) = q11EdgeS003G039082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P08LogY ^ 2) 5 q11EdgeS003G039082P08LogP5 q11EdgeS003G039082P08LogP6 q11EdgeS003G039082P08LogP5_exact hBridge19
def q11EdgeS003G039082P08LogPositive : QI := ⟨((291027186343 : Rat) / 1099511627776), ((36378398295 : Rat) / 137438953472)⟩
theorem q11EdgeS003G039082P08LogPositive_exact : logPos q11EdgeS003G039082P08LogArgument q11EdgeS003G039082P08LogK = q11EdgeS003G039082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G039082P08LogArgument q11EdgeS003G039082P08LogK q11EdgeS003G039082P08LogDown q11EdgeS003G039082P08LogUp q11EdgeS003G039082P08LogY q11EdgeS003G039082P08LogH0 q11EdgeS003G039082P08LogP6 q11EdgeS003G039082P08LogPositive
    q11EdgeS003G039082P08LogDown_exact q11EdgeS003G039082P08LogUp_exact q11EdgeS003G039082P08LogY_exact q11EdgeS003G039082P08LogH0_exact q11EdgeS003G039082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P08LogDown = N3.frac (358172498017) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G039082P08LogUp = N3.frac (1432689992069) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G039082P08LogY = N3.frac (83294591073) (633050404961) := rfl
  have hBridge7 : q11EdgeS003G039082P08LogH0 = N3.frac (4002845869374050832552500283893467014318400117971927105276115431593390156986925383882346892828464110033580495910563130892) (3979638639623427602862826134100697402642336619431664032341428521704556579131019752156211736698752789269961286123453016385) := rfl
  have hBridge8 : q11EdgeS003G039082P08LogP6 = N3.frac (111532543105533812005064312116349486284121170467999225864314955104402725116191812492782631112884439128630405860663160513144478395521) (4142471138681812570253994260308480359177286516239082347617445047701267068242780394469957655270433214573836138086762949862877002251197772885121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (358172498017 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 358172498016 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G039082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (633050404961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 633050404960 rfl
  have hInt15 : (0 : Int) * 633050404961 ≤ (83294591073 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83294591073 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G039082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (633050404961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3979638639623427602862826134100697402642336619431664032341428521704556579131019752156211736698752789269961286123453016385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2519311852412053984535177567125380582295252068374494657339839526682305120417828895579379692848806558510977287733244321862181218285985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83294591073 : Int) * (4002845869374050832552500283893467014318400117971927105276115431593390156986925383882346892828464110033580495910563130892 : Int) * (2519311852412053984535177567125380582295252068374494657339839526682305120417828895579379692848806558510977287733244321862181218285985 : Int) = (333415409817758738574975707950622743253865373646066626327738655628516337935969223658043629581679074379903963704898904768799713727116 : Int) * 633050404961 * 3979638639623427602862826134100697402642336619431664032341428521704556579131019752156211736698752789269961286123453016385 := rfl
  have hBridge21 : (q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogH0) = N3.frac (333415409817758738574975707950622743253865373646066626327738655628516337935969223658043629581679074379903963704898904768799713727116) (2519311852412053984535177567125380582295252068374494657339839526682305120417828895579379692848806558510977287733244321862181218285985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2519311852412053984535177567125380582295252068374494657339839526682305120417828895579379692848806558510977287733244321862181218285985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2519311852412053984535177567125380582295252068374494657339839526682305120417828895579379692848806558510977287733244321862181218285985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (333415409817758738574975707950622743253865373646066626327738655628516337935969223658043629581679074379903963704898904768799713727116 : Int) * (2519311852412053984535177567125380582295252068374494657339839526682305120417828895579379692848806558510977287733244321862181218285985 : Int) = (666830819635517477149951415901245486507730747292133252655477311257032675871938447316087259163358148759807927409797809537599427454232 : Int) * 1 * 2519311852412053984535177567125380582295252068374494657339839526682305120417828895579379692848806558510977287733244321862181218285985 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogH0)) = N3.frac (666830819635517477149951415901245486507730747292133252655477311257032675871938447316087259163358148759807927409797809537599427454232) (2519311852412053984535177567125380582295252068374494657339839526682305120417828895579379692848806558510977287733244321862181218285985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (633050404961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4142471138681812570253994260308480359177286516239082347617445047701267068242780394469957655270433214573836138086762949862877002251197772885121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2622393031881776239324791329116053140159695961898275982854250160955451079703905351383798018617469782455871974251081601164305225695654458772227154381485281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83294591073 : Int) * (111532543105533812005064312116349486284121170467999225864314955104402725116191812492782631112884439128630405860663160513144478395521 : Int) * (2622393031881776239324791329116053140159695961898275982854250160955451079703905351383798018617469782455871974251081601164305225695654458772227154381485281 : Int) = (9290057569307184354336690082797369657589495187314119550848679168699579010460023432617022022424716258724230102717960571538130169322804849784033 : Int) * 633050404961 * 4142471138681812570253994260308480359177286516239082347617445047701267068242780394469957655270433214573836138086762949862877002251197772885121 := rfl
  have hBridge31 : (q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogP6) = N3.frac (9290057569307184354336690082797369657589495187314119550848679168699579010460023432617022022424716258724230102717960571538130169322804849784033) (2622393031881776239324791329116053140159695961898275982854250160955451079703905351383798018617469782455871974251081601164305225695654458772227154381485281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (633050404961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (633050404961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (400752815221286093411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (83294591073 : Int) * (83294591073 : Int) * (400752815221286093411521 : Int) = (6937988902018291291329 : Int) * 633050404961 * 633050404961 := rfl
  have hBridge36 : (q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogY) = N3.frac (6937988902018291291329) (400752815221286093411521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G039082P08LogY ^ 2) = (q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogY) := pow_two q11EdgeS003G039082P08LogY
  have hBridge38 : (q11EdgeS003G039082P08LogY ^ 2) = N3.frac (6937988902018291291329) (400752815221286093411521) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (400752815221286093411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (400752815221286093411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 400752815221286093411521 - (6937988902018291291329 : Int) * 1) * (400752815221286093411521 : Int) = (393814826319267802120192 : Int) * 1 * 400752815221286093411521 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G039082P08LogY ^ 2)) = N3.frac (393814826319267802120192) (400752815221286093411521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (2622393031881776239324791329116053140159695961898275982854250160955451079703905351383798018617469782455871974251081601164305225695654458772227154381485281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (400752815221286093411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2576993141822664618694217269063851429208995202607430395250202817610429461942405803351975981984836261881583719377889393342100653498484278012254346345971712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (393814826319267802120192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (9290057569307184354336690082797369657589495187314119550848679168699579010460023432617022022424716258724230102717960571538130169322804849784033 : Int) * 400752815221286093411521 * (2576993141822664618694217269063851429208995202607430395250202817610429461942405803351975981984836261881583719377889393342100653498484278012254346345971712 : Int) = (9290057569307184354336690082797369657589495187314119550848679168699579010460023432617022022424716258724230102717960571538130169322804849784033 : Int) * 2622393031881776239324791329116053140159695961898275982854250160955451079703905351383798018617469782455871974251081601164305225695654458772227154381485281 * (393814826319267802120192 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogP6) / ((1 : Rat) - (q11EdgeS003G039082P08LogY ^ 2))) = N3.frac (9290057569307184354336690082797369657589495187314119550848679168699579010460023432617022022424716258724230102717960571538130169322804849784033) (2576993141822664618694217269063851429208995202607430395250202817610429461942405803351975981984836261881583719377889393342100653498484278012254346345971712) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2576993141822664618694217269063851429208995202607430395250202817610429461942405803351975981984836261881583719377889393342100653498484278012254346345971712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1288496570911332309347108634531925714604497601303715197625101408805214730971202901675987990992418130940791859688944696671050326749242139006127173172985856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (9290057569307184354336690082797369657589495187314119550848679168699579010460023432617022022424716258724230102717960571538130169322804849784033 : Int) * (1288496570911332309347108634531925714604497601303715197625101408805214730971202901675987990992418130940791859688944696671050326749242139006127173172985856 : Int) = (9290057569307184354336690082797369657589495187314119550848679168699579010460023432617022022424716258724230102717960571538130169322804849784033 : Int) * 1 * 2576993141822664618694217269063851429208995202607430395250202817610429461942405803351975981984836261881583719377889393342100653498484278012254346345971712 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogP6) / ((1 : Rat) - (q11EdgeS003G039082P08LogY ^ 2)))) = N3.frac (9290057569307184354336690082797369657589495187314119550848679168699579010460023432617022022424716258724230102717960571538130169322804849784033) (1288496570911332309347108634531925714604497601303715197625101408805214730971202901675987990992418130940791859688944696671050326749242139006127173172985856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS003G039082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS003G039082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS003G039082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G039082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1432689992069 : Int) * 274877906944 - (358172498017 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS003G039082P08LogUp - q11EdgeS003G039082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1432689992068 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (358172498017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1432689992068 : Int) = (1 : Int) * 1099511627776 * (358172498017 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G039082P08LogUp - q11EdgeS003G039082P08LogDown) / q11EdgeS003G039082P08LogDown) = N3.frac (1) (1432689992068) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2519311852412053984535177567125380582295252068374494657339839526682305120417828895579379692848806558510977287733244321862181218285985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1288496570911332309347108634531925714604497601303715197625101408805214730971202901675987990992418130940791859688944696671050326749242139006127173172985856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (496071179800862939098636824294791400122731576501930351085664042390007671423913117145255376532080980412204865980243708218354375798458223517358961671599554560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((666830819635517477149951415901245486507730747292133252655477311257032675871938447316087259163358148759807927409797809537599427454232 : Int) * 1288496570911332309347108634531925714604497601303715197625101408805214730971202901675987990992418130940791859688944696671050326749242139006127173172985856 - (9290057569307184354336690082797369657589495187314119550848679168699579010460023432617022022424716258724230102717960571538130169322804849784033 : Int) * 2519311852412053984535177567125380582295252068374494657339839526682305120417828895579379692848806558510977287733244321862181218285985) * (496071179800862939098636824294791400122731576501930351085664042390007671423913117145255376532080980412204865980243708218354375798458223517358961671599554560 : Int) = (131303931705971482263219198372322851331879406691551932989606486335221832946996485268429172928709846152681859076893871710589281833613030848483848444154673567 : Int) * 2519311852412053984535177567125380582295252068374494657339839526682305120417828895579379692848806558510977287733244321862181218285985 * 1288496570911332309347108634531925714604497601303715197625101408805214730971202901675987990992418130940791859688944696671050326749242139006127173172985856 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogP6) / ((1 : Rat) - (q11EdgeS003G039082P08LogY ^ 2))))) = N3.frac (131303931705971482263219198372322851331879406691551932989606486335221832946996485268429172928709846152681859076893871710589281833613030848483848444154673567) (496071179800862939098636824294791400122731576501930351085664042390007671423913117145255376532080980412204865980243708218354375798458223517358961671599554560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G039082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (496071179800862939098636824294791400122731576501930351085664042390007671423913117145255376532080980412204865980243708218354375798458223517358961671599554560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (496071179800862939098636824294791400122731576501930351085664042390007671423913117145255376532080980412204865980243708218354375798458223517358961671599554560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((131303931705971482263219198372322851331879406691551932989606486335221832946996485268429172928709846152681859076893871710589281833613030848483848444154673567 : Int) * 1 + (0 : Int) * 496071179800862939098636824294791400122731576501930351085664042390007671423913117145255376532080980412204865980243708218354375798458223517358961671599554560) * (496071179800862939098636824294791400122731576501930351085664042390007671423913117145255376532080980412204865980243708218354375798458223517358961671599554560 : Int) = (131303931705971482263219198372322851331879406691551932989606486335221832946996485268429172928709846152681859076893871710589281833613030848483848444154673567 : Int) * 496071179800862939098636824294791400122731576501930351085664042390007671423913117145255376532080980412204865980243708218354375798458223517358961671599554560 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogP6) / ((1 : Rat) - (q11EdgeS003G039082P08LogY ^ 2))))) + ((q11EdgeS003G039082P08LogK : Rat) * L2.lo)) = N3.frac (131303931705971482263219198372322851331879406691551932989606486335221832946996485268429172928709846152681859076893871710589281833613030848483848444154673567) (496071179800862939098636824294791400122731576501930351085664042390007671423913117145255376532080980412204865980243708218354375798458223517358961671599554560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2519311852412053984535177567125380582295252068374494657339839526682305120417828895579379692848806558510977287733244321862181218285985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1288496570911332309347108634531925714604497601303715197625101408805214730971202901675987990992418130940791859688944696671050326749242139006127173172985856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (496071179800862939098636824294791400122731576501930351085664042390007671423913117145255376532080980412204865980243708218354375798458223517358961671599554560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((666830819635517477149951415901245486507730747292133252655477311257032675871938447316087259163358148759807927409797809537599427454232 : Int) * 1288496570911332309347108634531925714604497601303715197625101408805214730971202901675987990992418130940791859688944696671050326749242139006127173172985856 + (9290057569307184354336690082797369657589495187314119550848679168699579010460023432617022022424716258724230102717960571538130169322804849784033 : Int) * 2519311852412053984535177567125380582295252068374494657339839526682305120417828895579379692848806558510977287733244321862181218285985) * (496071179800862939098636824294791400122731576501930351085664042390007671423913117145255376532080980412204865980243708218354375798458223517358961671599554560 : Int) = (131303931713124826591585730325162102695633381327895844283838358389375315906895161106483390971824953109948890596111528889682111473697391078862408178488378977 : Int) * 2519311852412053984535177567125380582295252068374494657339839526682305120417828895579379692848806558510977287733244321862181218285985 * 1288496570911332309347108634531925714604497601303715197625101408805214730971202901675987990992418130940791859688944696671050326749242139006127173172985856 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogP6) / ((1 : Rat) - (q11EdgeS003G039082P08LogY ^ 2))))) = N3.frac (131303931713124826591585730325162102695633381327895844283838358389375315906895161106483390971824953109948890596111528889682111473697391078862408178488378977) (496071179800862939098636824294791400122731576501930351085664042390007671423913117145255376532080980412204865980243708218354375798458223517358961671599554560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (496071179800862939098636824294791400122731576501930351085664042390007671423913117145255376532080980412204865980243708218354375798458223517358961671599554560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1432689992068 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (496071179800862939098636824294791400122731576501930351085664042390007671423913117145255376532080980412204865980243708218354375798458223517358961671599554560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((131303931713124826591585730325162102695633381327895844283838358389375315906895161106483390971824953109948890596111528889682111473697391078862408178488378977 : Int) * 1432689992068 + (1 : Int) * 496071179800862939098636824294791400122731576501930351085664042390007671423913117145255376532080980412204865980243708218354375798458223517358961671599554560) * (496071179800862939098636824294791400122731576501930351085664042390007671423913117145255376532080980412204865980243708218354375798458223517358961671599554560 : Int) = (131303931713471078176050848743714585172828784666536213699830192323256958694894796942454204314603744622036959371837447542732129596397415595718847946493068897 : Int) * 496071179800862939098636824294791400122731576501930351085664042390007671423913117145255376532080980412204865980243708218354375798458223517358961671599554560 * 1432689992068 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogP6) / ((1 : Rat) - (q11EdgeS003G039082P08LogY ^ 2))))) + ((q11EdgeS003G039082P08LogUp - q11EdgeS003G039082P08LogDown) / q11EdgeS003G039082P08LogDown)) = N3.frac (131303931713471078176050848743714585172828784666536213699830192323256958694894796942454204314603744622036959371837447542732129596397415595718847946493068897) (496071179800862939098636824294791400122731576501930351085664042390007671423913117145255376532080980412204865980243708218354375798458223517358961671599554560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G039082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (496071179800862939098636824294791400122731576501930351085664042390007671423913117145255376532080980412204865980243708218354375798458223517358961671599554560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (496071179800862939098636824294791400122731576501930351085664042390007671423913117145255376532080980412204865980243708218354375798458223517358961671599554560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((131303931713471078176050848743714585172828784666536213699830192323256958694894796942454204314603744622036959371837447542732129596397415595718847946493068897 : Int) * 1 + (0 : Int) * 496071179800862939098636824294791400122731576501930351085664042390007671423913117145255376532080980412204865980243708218354375798458223517358961671599554560) * (496071179800862939098636824294791400122731576501930351085664042390007671423913117145255376532080980412204865980243708218354375798458223517358961671599554560 : Int) = (131303931713471078176050848743714585172828784666536213699830192323256958694894796942454204314603744622036959371837447542732129596397415595718847946493068897 : Int) * 496071179800862939098636824294791400122731576501930351085664042390007671423913117145255376532080980412204865980243708218354375798458223517358961671599554560 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogP6) / ((1 : Rat) - (q11EdgeS003G039082P08LogY ^ 2))))) + ((q11EdgeS003G039082P08LogUp - q11EdgeS003G039082P08LogDown) / q11EdgeS003G039082P08LogDown)) + ((q11EdgeS003G039082P08LogK : Rat) * L2.hi)) = N3.frac (131303931713471078176050848743714585172828784666536213699830192323256958694894796942454204314603744622036959371837447542732129596397415595718847946493068897) (496071179800862939098636824294791400122731576501930351085664042390007671423913117145255376532080980412204865980243708218354375798458223517358961671599554560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (496071179800862939098636824294791400122731576501930351085664042390007671423913117145255376532080980412204865980243708218354375798458223517358961671599554560 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (291027186343 : Int) * 496071179800862939098636824294791400122731576501930351085664042390007671423913117145255376532080980412204865980243708218354375798458223517358961671599554560 ≤ (131303931705971482263219198372322851331879406691551932989606486335221832946996485268429172928709846152681859076893871710589281833613030848483848444154673567 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123844873406013774924541606284300467963928204426540259596244672919773757967139565086595542944883418377694606292599386747338711814207190855791830161174822912 rfl
  have hInt114 : (131303931705971482263219198372322851331879406691551932989606486335221832946996485268429172928709846152681859076893871710589281833613030848483848444154673567 : Int) * 1099511627776 < ((291027186343 : Int)+1) * 496071179800862939098636824294791400122731576501930351085664042390007671423913117145255376532080980412204865980243708218354375798458223517358961671599554560 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 372226306394849164174095218010490932158803372075390091489419369470233913456773552058659833587197562034510259687644321471015663984251032661567131510424731647 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogP6) / ((1 : Rat) - (q11EdgeS003G039082P08LogY ^ 2))))) + ((q11EdgeS003G039082P08LogK : Rat) * L2.lo))) = N3.frac (291027186343) 1099511627776 := root129_rdn_cert (291027186343 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (496071179800862939098636824294791400122731576501930351085664042390007671423913117145255376532080980412204865980243708218354375798458223517358961671599554560 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((291027186360 : Int)-1) * 496071179800862939098636824294791400122731576501930351085664042390007671423913117145255376532080980412204865980243708218354375798458223517358961671599554560 < (131303931713471078176050848743714585172828784666536213699830192323256958694894796942454204314603744622036959371837447542732129596397415595718847946493068897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 432598906371971254647792635580833328489872072106238978233359485616173094813975447636199029298688910043565515882176341068887486585896232592687411087678636031 rfl
  have hInt118 : (131303931713471078176050848743714585172828784666536213699830192323256958694894796942454204314603744622036959371837447542732129596397415595718847946493068897 : Int) * 1099511627776 ≤ (291027186360 : Int) * 496071179800862939098636824294791400122731576501930351085664042390007671423913117145255376532080980412204865980243708218354375798458223517358961671599554560 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63472273428891684450844188713958071632859504395691372852304556773834576609937669509056347233392070368639350098067367149466889212561990924671550583920918528 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogP6) / ((1 : Rat) - (q11EdgeS003G039082P08LogY ^ 2))))) + ((q11EdgeS003G039082P08LogUp - q11EdgeS003G039082P08LogDown) / q11EdgeS003G039082P08LogDown)) + ((q11EdgeS003G039082P08LogK : Rat) * L2.hi))) = N3.frac (291027186360) 1099511627776 := root129_rup_cert (291027186360 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G039082P08LogPositive.lo = N3.frac (291027186343) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G039082P08LogPositive.hi = N3.frac (36378398295) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (291027186343 : Int) * 1099511627776 = (291027186343 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogP6) / ((1 : Rat) - (q11EdgeS003G039082P08LogY ^ 2))))) + ((q11EdgeS003G039082P08LogK : Rat) * L2.lo))) = q11EdgeS003G039082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (291027186360 : Int) * 137438953472 = (36378398295 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G039082P08LogY * q11EdgeS003G039082P08LogP6) / ((1 : Rat) - (q11EdgeS003G039082P08LogY ^ 2))))) + ((q11EdgeS003G039082P08LogUp - q11EdgeS003G039082P08LogDown) / q11EdgeS003G039082P08LogDown)) + ((q11EdgeS003G039082P08LogK : Rat) * L2.hi))) = q11EdgeS003G039082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G039082P08LogValue : QI := ⟨((291027186343 : Rat) / 1099511627776), ((36378398295 : Rat) / 137438953472)⟩
theorem q11EdgeS003G039082P08LogValue_exact : logI q11EdgeS003G039082P08LogArgument = q11EdgeS003G039082P08LogValue := by
  refine q11LogI082_exact q11EdgeS003G039082P08LogArgument q11EdgeS003G039082P08LogK q11EdgeS003G039082P08LogPositive q11EdgeS003G039082P08LogValue q11EdgeS003G039082P08LogK_exact q11EdgeS003G039082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P08LogArgument = N3.frac (36679481819275988792565948542524462835402081) (28149506860782284146139968527831702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (28149506860782284146139968527831702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28149506860782284146139968527831702024999999 rfl
  have hInt7 : (0 : Int) * 28149506860782284146139968527831702025000000 < (36679481819275988792565948542524462835402081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36679481819275988792565948542524462835402080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G039082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G039082P08LogPositive.lo = N3.frac (291027186343) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G039082P08LogPositive.hi = N3.frac (36378398295) (137438953472) := rfl
  have hBridge11 : q11EdgeS003G039082P08LogValue.lo = N3.frac (291027186343) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G039082P08LogValue.hi = N3.frac (36378398295) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (291027186343 : Int) * 1099511627776 = (291027186343 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G039082P08LogPositive.lo = q11EdgeS003G039082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (36378398295 : Int) * 137438953472 = (36378398295 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS003G039082P08LogPositive.hi = q11EdgeS003G039082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G039082P08AtanMagnitude : Rat := ((5354083639119660310991 : Rat) / 2830772015650000000000)
def q11EdgeS003G039082P08AtanReduced : Rat := ((2830772015650000000000 : Rat) / 5354083639119660310991)
def q11EdgeS003G039082P08AtanRatio : Rat := ((307460392180339689009 : Rat) / 13538939293889320621982)
def q11EdgeS003G039082P08AtanDown : Rat := ((12484592365 : Rat) / 549755813888)
def q11EdgeS003G039082P08AtanUp : Rat := ((24969184731 : Rat) / 1099511627776)
def q11EdgeS003G039082P08AtanIndex : Nat := 2
theorem q11EdgeS003G039082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G039082P08AtanArgument = q11EdgeS003G039082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS003G039082P08AtanArgument = N3.frac (5354083639119660310991) (2830772015650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt5 : (0 : Int) * 2830772015650000000000 ≤ (5354083639119660310991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5354083639119660310991 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G039082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G039082P08AtanMagnitude = N3.frac (5354083639119660310991) (2830772015650000000000) := rfl
  have hInt8 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5354083639119660310991 : Int) * 2830772015650000000000 = (5354083639119660310991 : Int) * 2830772015650000000000 := rfl
  have hBridge11 : q11EdgeS003G039082P08AtanArgument = q11EdgeS003G039082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G039082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS003G039082P08AtanMagnitude = q11EdgeS003G039082P08AtanReduced := by
  have hBridge1 : q11EdgeS003G039082P08AtanMagnitude = N3.frac (5354083639119660310991) (2830772015650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt5 : (1 : Int) * 2830772015650000000000 < (5354083639119660310991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2523311623469660310990 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G039082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5354083639119660310991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5354083639119660310991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2830772015650000000000 * (5354083639119660310991 : Int) = (2830772015650000000000 : Int) * 1 * (5354083639119660310991 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G039082P08AtanMagnitude) = N3.frac (2830772015650000000000) (5354083639119660310991) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G039082P08AtanReduced = N3.frac (2830772015650000000000) (5354083639119660310991) := rfl
  have hInt14 : (5354083639119660310991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5354083639119660310991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2830772015650000000000 : Int) * 5354083639119660310991 = (2830772015650000000000 : Int) * 5354083639119660310991 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G039082P08AtanMagnitude) = q11EdgeS003G039082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G039082P08AtanIndex_exact : atIdx q11EdgeS003G039082P08AtanReduced = q11EdgeS003G039082P08AtanIndex := by
  have hBridge1 : q11EdgeS003G039082P08AtanReduced = N3.frac (2830772015650000000000) (5354083639119660310991) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5354083639119660310991 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5354083639119660310990 rfl
  have hInt12 : (1 : Int) * 5354083639119660310991 ≤ (2830772015650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17292092486080339689009 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G039082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (5354083639119660310991 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5354083639119660310990 rfl
  have hInt24 : (3 : Int) * 5354083639119660310991 ≤ (2830772015650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6583925207841019067027 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G039082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (5354083639119660310991 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5354083639119660310990 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (2830772015650000000000 : Int) * 8 < (5 : Int) * 5354083639119660310991 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4124242070398301554954 rfl
  have hBridge37 : q11EdgeS003G039082P08AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS003G039082P08AtanIndex]
theorem q11EdgeS003G039082P08AtanRatio_exact : (q11EdgeS003G039082P08AtanReduced - (q11EdgeS003G039082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS003G039082P08AtanReduced * ((q11EdgeS003G039082P08AtanIndex : Rat) / 4)) = q11EdgeS003G039082P08AtanRatio := by
  have hBridge1 : q11EdgeS003G039082P08AtanReduced = N3.frac (2830772015650000000000) (5354083639119660310991) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS003G039082P08AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS003G039082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G039082P08AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G039082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5354083639119660310991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10708167278239320621982 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2830772015650000000000 : Int) * 2 - (1 : Int) * 5354083639119660310991) * (10708167278239320621982 : Int) = (307460392180339689009 : Int) * 5354083639119660310991 * 2 := rfl
  have hBridge16 : (q11EdgeS003G039082P08AtanReduced - ((q11EdgeS003G039082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (307460392180339689009) (10708167278239320621982) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5354083639119660310991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5354083639119660310991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2830772015650000000000 : Int) * (1 : Int) * (5354083639119660310991 : Int) = (1415386007825000000000 : Int) * 5354083639119660310991 * 2 := rfl
  have hBridge22 : (q11EdgeS003G039082P08AtanReduced * ((q11EdgeS003G039082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (1415386007825000000000) (5354083639119660310991) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5354083639119660310991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5354083639119660310991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5354083639119660310991 + (1415386007825000000000 : Int) * 1) * (5354083639119660310991 : Int) = (6769469646944660310991 : Int) * 1 * 5354083639119660310991 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G039082P08AtanReduced * ((q11EdgeS003G039082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (6769469646944660310991) (5354083639119660310991) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10708167278239320621982 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5354083639119660310991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13538939293889320621982 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6769469646944660310991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (307460392180339689009 : Int) * 5354083639119660310991 * (13538939293889320621982 : Int) = (307460392180339689009 : Int) * 10708167278239320621982 * (6769469646944660310991 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G039082P08AtanReduced - ((q11EdgeS003G039082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G039082P08AtanReduced * ((q11EdgeS003G039082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (307460392180339689009) (13538939293889320621982) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G039082P08AtanRatio = N3.frac (307460392180339689009) (13538939293889320621982) := rfl
  have hInt35 : (13538939293889320621982 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (13538939293889320621982 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (307460392180339689009 : Int) * 13538939293889320621982 = (307460392180339689009 : Int) * 13538939293889320621982 := rfl
  have hBridge38 : ((q11EdgeS003G039082P08AtanReduced - ((q11EdgeS003G039082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G039082P08AtanReduced * ((q11EdgeS003G039082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G039082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G039082P08AtanDown_exact : rdn q11EdgeS003G039082P08AtanRatio = q11EdgeS003G039082P08AtanDown := by
  have hBridge1 : q11EdgeS003G039082P08AtanRatio = N3.frac (307460392180339689009) (13538939293889320621982) := rfl
  have hInt2 : 0 < (13538939293889320621982 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (24969184730 : Int) * 13538939293889320621982 ≤ (307460392180339689009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5474426422436149579124 rfl
  have hInt4 : (307460392180339689009 : Int) * 1099511627776 < ((24969184730 : Int)+1) * 13538939293889320621982 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8064512871453171042857 rfl
  have hBridge5 : (rdn q11EdgeS003G039082P08AtanRatio) = N3.frac (24969184730) 1099511627776 := root129_rdn_cert (24969184730 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G039082P08AtanDown = N3.frac (12484592365) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24969184730 : Int) * 549755813888 = (12484592365 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G039082P08AtanRatio) = q11EdgeS003G039082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G039082P08AtanUp_exact : rup q11EdgeS003G039082P08AtanRatio = q11EdgeS003G039082P08AtanUp := by
  have hBridge1 : q11EdgeS003G039082P08AtanRatio = N3.frac (307460392180339689009) (13538939293889320621982) := rfl
  have hInt2 : 0 < (13538939293889320621982 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((24969184731 : Int)-1) * 13538939293889320621982 < (307460392180339689009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5474426422436149579123 rfl
  have hInt4 : (307460392180339689009 : Int) * 1099511627776 ≤ (24969184731 : Int) * 13538939293889320621982 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8064512871453171042858 rfl
  have hBridge5 : (rup q11EdgeS003G039082P08AtanRatio) = N3.frac (24969184731) 1099511627776 := root129_rup_cert (24969184731 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G039082P08AtanUp = N3.frac (24969184731) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24969184731 : Int) * 1099511627776 = (24969184731 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G039082P08AtanRatio) = q11EdgeS003G039082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G039082P08AtanH0 : Rat := ((249608208329034383013007508996992365176425932658809074624334205384703000092355341906781040345251079523613332866976840751 : Rat) / (99 * 2 ^ 390))
def q11EdgeS003G039082P08AtanH1 : Rat := ((275256911532584065002274091757470840189341442696971977363604124571331446180469096996054058642473 : Rat) / (99 * 2 ^ 312))
def q11EdgeS003G039082P08AtanH2 : Rat := ((2732085175514440290318713324280169390311786638316347976418806149750892091 : Rat) / (495 * 2 ^ 234))
def q11EdgeS003G039082P08AtanH3 : Rat := ((9039415647878524389429611185524788536660216040239 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G039082P08AtanH4 : Rat := ((3323143218521548283802959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G039082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G039082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G039082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G039082P08AtanP1 : Rat := ((155865046520216293225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G039082P08AtanP2 : Rat := ((24293912726749189217553218436759180900625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G039082P08AtanP3 : Rat := ((3786571837312837034497751918123191221337827223860354585765625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G039082P08AtanP4 : Rat := ((590194195574906226009557516409781385822296857859271468958796023484873786125390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G039082P08AtanP5 : Rat := ((91990645749244392067554493456522425160269630240969648986865226585832450574799259408715895992666015625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G039082P08AtanP6 : Rat := ((14338126279130714377897436716109359174281597005874669009440196263277602744265292747445527257905492858466690183867431640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G039082P08AtanH6_exact : hsum (-q11EdgeS003G039082P08AtanDown ^ 2) 6 0 = q11EdgeS003G039082P08AtanH6 := by
  have hBridge1 : q11EdgeS003G039082P08AtanDown = N3.frac (12484592365) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12484592365 : Int) * (12484592365 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (155865046520216293225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G039082P08AtanDown * q11EdgeS003G039082P08AtanDown) = N3.frac (155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P08AtanDown ^ 2) = (q11EdgeS003G039082P08AtanDown * q11EdgeS003G039082P08AtanDown) := pow_two q11EdgeS003G039082P08AtanDown
  have hBridge8 : (q11EdgeS003G039082P08AtanDown ^ 2) = N3.frac (155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P08AtanDown ^ 2)) = N3.frac (-155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G039082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G039082P08AtanH5_exact : hsum (-q11EdgeS003G039082P08AtanDown ^ 2) 5 1 = q11EdgeS003G039082P08AtanH5 := by
  have hBridge1 : q11EdgeS003G039082P08AtanDown = N3.frac (12484592365) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12484592365 : Int) * (12484592365 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (155865046520216293225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G039082P08AtanDown * q11EdgeS003G039082P08AtanDown) = N3.frac (155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P08AtanDown ^ 2) = (q11EdgeS003G039082P08AtanDown * q11EdgeS003G039082P08AtanDown) := pow_two q11EdgeS003G039082P08AtanDown
  have hBridge8 : (q11EdgeS003G039082P08AtanDown ^ 2) = N3.frac (155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P08AtanDown ^ 2)) = N3.frac (-155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-155865046520216293225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P08AtanDown ^ 2)) * q11EdgeS003G039082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G039082P08AtanDown ^ 2)) * q11EdgeS003G039082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G039082P08AtanDown ^ 2)) * q11EdgeS003G039082P08AtanH6)) = q11EdgeS003G039082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P08AtanDown ^ 2) 5 0 q11EdgeS003G039082P08AtanH6 q11EdgeS003G039082P08AtanH5 q11EdgeS003G039082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_37e66831a26d4216 : q11EdgeS003G039082P08AtanH4 = N3.frac (3323143218521548283802959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G039082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P08AtanH4_exact : hsum (-q11EdgeS003G039082P08AtanDown ^ 2) 4 2 = q11EdgeS003G039082P08AtanH4 := by
  have hBridge1 : q11EdgeS003G039082P08AtanDown = N3.frac (12484592365) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12484592365 : Int) * (12484592365 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (155865046520216293225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G039082P08AtanDown * q11EdgeS003G039082P08AtanDown) = N3.frac (155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P08AtanDown ^ 2) = (q11EdgeS003G039082P08AtanDown * q11EdgeS003G039082P08AtanDown) := pow_two q11EdgeS003G039082P08AtanDown
  have hBridge8 : (q11EdgeS003G039082P08AtanDown ^ 2) = N3.frac (155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P08AtanDown ^ 2)) = N3.frac (-155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P08AtanH4 = N3.frac (3323143218521548283802959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_37e66831a26d4216
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-155865046520216293225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-155865046520216293225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P08AtanDown ^ 2)) * q11EdgeS003G039082P08AtanH5) = N3.frac (-155865046520216293225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-155865046520216293225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323143218521548283802959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G039082P08AtanDown ^ 2)) * q11EdgeS003G039082P08AtanH5)) = N3.frac (3323143218521548283802959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323143218521548283802959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323143218521548283802959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G039082P08AtanDown ^ 2)) * q11EdgeS003G039082P08AtanH5)) = q11EdgeS003G039082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P08AtanDown ^ 2) 4 1 q11EdgeS003G039082P08AtanH5 q11EdgeS003G039082P08AtanH4 q11EdgeS003G039082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b6024d0126f39fc1 : q11EdgeS003G039082P08AtanH3 = N3.frac (9039415647878524389429611185524788536660216040239) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G039082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P08AtanH3_exact : hsum (-q11EdgeS003G039082P08AtanDown ^ 2) 3 3 = q11EdgeS003G039082P08AtanH3 := by
  have hBridge1 : q11EdgeS003G039082P08AtanDown = N3.frac (12484592365) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12484592365 : Int) * (12484592365 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (155865046520216293225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G039082P08AtanDown * q11EdgeS003G039082P08AtanDown) = N3.frac (155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P08AtanDown ^ 2) = (q11EdgeS003G039082P08AtanDown * q11EdgeS003G039082P08AtanDown) := pow_two q11EdgeS003G039082P08AtanDown
  have hBridge8 : (q11EdgeS003G039082P08AtanDown ^ 2) = N3.frac (155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P08AtanDown ^ 2)) = N3.frac (-155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P08AtanH3 = N3.frac (9039415647878524389429611185524788536660216040239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b6024d0126f39fc1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P08AtanH4 = N3.frac (3323143218521548283802959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_37e66831a26d4216
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-155865046520216293225 : Int) * (3323143218521548283802959 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-517961872348202422241245272458949637266652775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P08AtanDown ^ 2)) * q11EdgeS003G039082P08AtanH4) = N3.frac (-517961872348202422241245272458949637266652775) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-517961872348202422241245272458949637266652775 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9039415647878524389429611185524788536660216040239 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G039082P08AtanDown ^ 2)) * q11EdgeS003G039082P08AtanH4)) = N3.frac (9039415647878524389429611185524788536660216040239) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9039415647878524389429611185524788536660216040239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9039415647878524389429611185524788536660216040239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G039082P08AtanDown ^ 2)) * q11EdgeS003G039082P08AtanH4)) = q11EdgeS003G039082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P08AtanDown ^ 2) 3 2 q11EdgeS003G039082P08AtanH4 q11EdgeS003G039082P08AtanH3 q11EdgeS003G039082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9b33ded8be1c2e27 : q11EdgeS003G039082P08AtanH2 = N3.frac (2732085175514440290318713324280169390311786638316347976418806149750892091) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G039082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P08AtanH2_exact : hsum (-q11EdgeS003G039082P08AtanDown ^ 2) 2 4 = q11EdgeS003G039082P08AtanH2 := by
  have hBridge1 : q11EdgeS003G039082P08AtanDown = N3.frac (12484592365) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12484592365 : Int) * (12484592365 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (155865046520216293225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G039082P08AtanDown * q11EdgeS003G039082P08AtanDown) = N3.frac (155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P08AtanDown ^ 2) = (q11EdgeS003G039082P08AtanDown * q11EdgeS003G039082P08AtanDown) := pow_two q11EdgeS003G039082P08AtanDown
  have hBridge8 : (q11EdgeS003G039082P08AtanDown ^ 2) = N3.frac (155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P08AtanDown ^ 2)) = N3.frac (-155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P08AtanH2 = N3.frac (2732085175514440290318713324280169390311786638316347976418806149750892091) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9b33ded8be1c2e27
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P08AtanH3 = N3.frac (9039415647878524389429611185524788536660216040239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b6024d0126f39fc1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-155865046520216293225 : Int) * (9039415647878524389429611185524788536660216040239 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-201275562924593901089999436306537771770502932625019885110688574725825 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P08AtanDown ^ 2)) * q11EdgeS003G039082P08AtanH3) = N3.frac (-201275562924593901089999436306537771770502932625019885110688574725825) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-201275562924593901089999436306537771770502932625019885110688574725825 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2732085175514440290318713324280169390311786638316347976418806149750892091 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G039082P08AtanDown ^ 2)) * q11EdgeS003G039082P08AtanH3)) = N3.frac (2732085175514440290318713324280169390311786638316347976418806149750892091) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2732085175514440290318713324280169390311786638316347976418806149750892091 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2732085175514440290318713324280169390311786638316347976418806149750892091 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G039082P08AtanDown ^ 2)) * q11EdgeS003G039082P08AtanH3)) = q11EdgeS003G039082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P08AtanDown ^ 2) 2 3 q11EdgeS003G039082P08AtanH3 q11EdgeS003G039082P08AtanH2 q11EdgeS003G039082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0291e1dd7a7ec4c3 : q11EdgeS003G039082P08AtanH1 = N3.frac (275256911532584065002274091757470840189341442696971977363604124571331446180469096996054058642473) (((99 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G039082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P08AtanH1_exact : hsum (-q11EdgeS003G039082P08AtanDown ^ 2) 1 5 = q11EdgeS003G039082P08AtanH1 := by
  have hBridge1 : q11EdgeS003G039082P08AtanDown = N3.frac (12484592365) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12484592365 : Int) * (12484592365 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (155865046520216293225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G039082P08AtanDown * q11EdgeS003G039082P08AtanDown) = N3.frac (155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P08AtanDown ^ 2) = (q11EdgeS003G039082P08AtanDown * q11EdgeS003G039082P08AtanDown) := pow_two q11EdgeS003G039082P08AtanDown
  have hBridge8 : (q11EdgeS003G039082P08AtanDown ^ 2) = N3.frac (155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P08AtanDown ^ 2)) = N3.frac (-155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P08AtanH1 = N3.frac (275256911532584065002274091757470840189341442696971977363604124571331446180469096996054058642473) (((99 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0291e1dd7a7ec4c3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P08AtanH2 = N3.frac (2732085175514440290318713324280169390311786638316347976418806149750892091) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9b33ded8be1c2e27
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-155865046520216293225 : Int) * (2732085175514440290318713324280169390311786638316347976418806149750892091 : Int) * (((99 * 2 ^ 312 : Nat) : Int) : Int) = (-85167316595750306459175053447987083663437138065293762381707687001565345941598905343397876695 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P08AtanDown ^ 2)) * q11EdgeS003G039082P08AtanH2) = N3.frac (-85167316595750306459175053447987083663437138065293762381707687001565345941598905343397876695) (((99 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 312 : Nat) : Int) + (-85167316595750306459175053447987083663437138065293762381707687001565345941598905343397876695 : Int) * 3) * (((99 * 2 ^ 312 : Nat) : Int) : Int) = (275256911532584065002274091757470840189341442696971977363604124571331446180469096996054058642473 : Int) * 3 * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G039082P08AtanDown ^ 2)) * q11EdgeS003G039082P08AtanH2)) = N3.frac (275256911532584065002274091757470840189341442696971977363604124571331446180469096996054058642473) (((99 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (275256911532584065002274091757470840189341442696971977363604124571331446180469096996054058642473 : Int) * ((99 * 2 ^ 312 : Nat) : Int) = (275256911532584065002274091757470840189341442696971977363604124571331446180469096996054058642473 : Int) * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G039082P08AtanDown ^ 2)) * q11EdgeS003G039082P08AtanH2)) = q11EdgeS003G039082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P08AtanDown ^ 2) 1 4 q11EdgeS003G039082P08AtanH2 q11EdgeS003G039082P08AtanH1 q11EdgeS003G039082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f74b79c2ab25e37d : q11EdgeS003G039082P08AtanH0 = N3.frac (249608208329034383013007508996992365176425932658809074624334205384703000092355341906781040345251079523613332866976840751) (((99 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G039082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P08AtanH0_exact : hsum (-q11EdgeS003G039082P08AtanDown ^ 2) 0 6 = q11EdgeS003G039082P08AtanH0 := by
  have hBridge1 : q11EdgeS003G039082P08AtanDown = N3.frac (12484592365) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12484592365 : Int) * (12484592365 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (155865046520216293225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G039082P08AtanDown * q11EdgeS003G039082P08AtanDown) = N3.frac (155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P08AtanDown ^ 2) = (q11EdgeS003G039082P08AtanDown * q11EdgeS003G039082P08AtanDown) := pow_two q11EdgeS003G039082P08AtanDown
  have hBridge8 : (q11EdgeS003G039082P08AtanDown ^ 2) = N3.frac (155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P08AtanDown ^ 2)) = N3.frac (-155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P08AtanH0 = N3.frac (249608208329034383013007508996992365176425932658809074624334205384703000092355341906781040345251079523613332866976840751) (((99 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f74b79c2ab25e37d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P08AtanH1 = N3.frac (275256911532584065002274091757470840189341442696971977363604124571331446180469096996054058642473) (((99 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0291e1dd7a7ec4c3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-155865046520216293225 : Int) * (275256911532584065002274091757470840189341442696971977363604124571331446180469096996054058642473 : Int) * (((99 * 2 ^ 390 : Nat) : Int) : Int) = (-42902931321037275992489077517571892559295358859995463786181624597893051850984527139750645699745976537462079607145425 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P08AtanDown ^ 2)) * q11EdgeS003G039082P08AtanH1) = N3.frac (-42902931321037275992489077517571892559295358859995463786181624597893051850984527139750645699745976537462079607145425) (((99 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 390 : Nat) : Int) + (-42902931321037275992489077517571892559295358859995463786181624597893051850984527139750645699745976537462079607145425 : Int) * 1) * (((99 * 2 ^ 390 : Nat) : Int) : Int) = (249608208329034383013007508996992365176425932658809074624334205384703000092355341906781040345251079523613332866976840751 : Int) * 1 * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G039082P08AtanDown ^ 2)) * q11EdgeS003G039082P08AtanH1)) = N3.frac (249608208329034383013007508996992365176425932658809074624334205384703000092355341906781040345251079523613332866976840751) (((99 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (249608208329034383013007508996992365176425932658809074624334205384703000092355341906781040345251079523613332866976840751 : Int) * ((99 * 2 ^ 390 : Nat) : Int) = (249608208329034383013007508996992365176425932658809074624334205384703000092355341906781040345251079523613332866976840751 : Int) * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G039082P08AtanDown ^ 2)) * q11EdgeS003G039082P08AtanH1)) = q11EdgeS003G039082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P08AtanDown ^ 2) 0 5 q11EdgeS003G039082P08AtanH1 q11EdgeS003G039082P08AtanH0 q11EdgeS003G039082P08AtanH1_exact hBridge33
theorem q11EdgeS003G039082P08AtanP0_exact : (q11EdgeS003G039082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G039082P08AtanP0 := by
  have hBridge1 : q11EdgeS003G039082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G039082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3a07ce602061afa6 : q11EdgeS003G039082P08AtanP1 = N3.frac (155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G039082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P08AtanP1_exact : (q11EdgeS003G039082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G039082P08AtanP1 := by
  have hBridge1 : q11EdgeS003G039082P08AtanP1 = N3.frac (155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3a07ce602061afa6
  have hBridge2 : q11EdgeS003G039082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G039082P08AtanDown = N3.frac (12484592365) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12484592365 : Int) * (12484592365 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (155865046520216293225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G039082P08AtanDown * q11EdgeS003G039082P08AtanDown) = N3.frac (155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P08AtanDown ^ 2) = (q11EdgeS003G039082P08AtanDown * q11EdgeS003G039082P08AtanDown) := pow_two q11EdgeS003G039082P08AtanDown
  have hBridge10 : (q11EdgeS003G039082P08AtanDown ^ 2) = N3.frac (155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (155865046520216293225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (155865046520216293225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P08AtanP0 * (q11EdgeS003G039082P08AtanDown ^ 2)) = N3.frac (155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (155865046520216293225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (155865046520216293225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P08AtanP0 * (q11EdgeS003G039082P08AtanDown ^ 2)) = q11EdgeS003G039082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P08AtanDown ^ 2) 0 q11EdgeS003G039082P08AtanP0 q11EdgeS003G039082P08AtanP1 q11EdgeS003G039082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6143238b94ab27f5 : q11EdgeS003G039082P08AtanP2 = N3.frac (24293912726749189217553218436759180900625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G039082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P08AtanP2_exact : (q11EdgeS003G039082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G039082P08AtanP2 := by
  have hBridge1 : q11EdgeS003G039082P08AtanP2 = N3.frac (24293912726749189217553218436759180900625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6143238b94ab27f5
  have hBridge2 : q11EdgeS003G039082P08AtanP1 = N3.frac (155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3a07ce602061afa6
  have hBridge3 : q11EdgeS003G039082P08AtanDown = N3.frac (12484592365) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12484592365 : Int) * (12484592365 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (155865046520216293225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G039082P08AtanDown * q11EdgeS003G039082P08AtanDown) = N3.frac (155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P08AtanDown ^ 2) = (q11EdgeS003G039082P08AtanDown * q11EdgeS003G039082P08AtanDown) := pow_two q11EdgeS003G039082P08AtanDown
  have hBridge10 : (q11EdgeS003G039082P08AtanDown ^ 2) = N3.frac (155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (155865046520216293225 : Int) * (155865046520216293225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (24293912726749189217553218436759180900625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P08AtanP1 * (q11EdgeS003G039082P08AtanDown ^ 2)) = N3.frac (24293912726749189217553218436759180900625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24293912726749189217553218436759180900625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (24293912726749189217553218436759180900625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P08AtanP1 * (q11EdgeS003G039082P08AtanDown ^ 2)) = q11EdgeS003G039082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P08AtanDown ^ 2) 1 q11EdgeS003G039082P08AtanP1 q11EdgeS003G039082P08AtanP2 q11EdgeS003G039082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1744392f24839804 : q11EdgeS003G039082P08AtanP3 = N3.frac (3786571837312837034497751918123191221337827223860354585765625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G039082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P08AtanP3_exact : (q11EdgeS003G039082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G039082P08AtanP3 := by
  have hBridge1 : q11EdgeS003G039082P08AtanP3 = N3.frac (3786571837312837034497751918123191221337827223860354585765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1744392f24839804
  have hBridge2 : q11EdgeS003G039082P08AtanP2 = N3.frac (24293912726749189217553218436759180900625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6143238b94ab27f5
  have hBridge3 : q11EdgeS003G039082P08AtanDown = N3.frac (12484592365) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12484592365 : Int) * (12484592365 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (155865046520216293225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G039082P08AtanDown * q11EdgeS003G039082P08AtanDown) = N3.frac (155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P08AtanDown ^ 2) = (q11EdgeS003G039082P08AtanDown * q11EdgeS003G039082P08AtanDown) := pow_two q11EdgeS003G039082P08AtanDown
  have hBridge10 : (q11EdgeS003G039082P08AtanDown ^ 2) = N3.frac (155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24293912726749189217553218436759180900625 : Int) * (155865046520216293225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (3786571837312837034497751918123191221337827223860354585765625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P08AtanP2 * (q11EdgeS003G039082P08AtanDown ^ 2)) = N3.frac (3786571837312837034497751918123191221337827223860354585765625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3786571837312837034497751918123191221337827223860354585765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (3786571837312837034497751918123191221337827223860354585765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P08AtanP2 * (q11EdgeS003G039082P08AtanDown ^ 2)) = q11EdgeS003G039082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P08AtanDown ^ 2) 2 q11EdgeS003G039082P08AtanP2 q11EdgeS003G039082P08AtanP3 q11EdgeS003G039082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_587a284d791ed9a4 : q11EdgeS003G039082P08AtanP4 = N3.frac (590194195574906226009557516409781385822296857859271468958796023484873786125390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G039082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P08AtanP4_exact : (q11EdgeS003G039082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G039082P08AtanP4 := by
  have hBridge1 : q11EdgeS003G039082P08AtanP4 = N3.frac (590194195574906226009557516409781385822296857859271468958796023484873786125390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_587a284d791ed9a4
  have hBridge2 : q11EdgeS003G039082P08AtanP3 = N3.frac (3786571837312837034497751918123191221337827223860354585765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1744392f24839804
  have hBridge3 : q11EdgeS003G039082P08AtanDown = N3.frac (12484592365) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12484592365 : Int) * (12484592365 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (155865046520216293225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G039082P08AtanDown * q11EdgeS003G039082P08AtanDown) = N3.frac (155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P08AtanDown ^ 2) = (q11EdgeS003G039082P08AtanDown * q11EdgeS003G039082P08AtanDown) := pow_two q11EdgeS003G039082P08AtanDown
  have hBridge10 : (q11EdgeS003G039082P08AtanDown ^ 2) = N3.frac (155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3786571837312837034497751918123191221337827223860354585765625 : Int) * (155865046520216293225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (590194195574906226009557516409781385822296857859271468958796023484873786125390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P08AtanP3 * (q11EdgeS003G039082P08AtanDown ^ 2)) = N3.frac (590194195574906226009557516409781385822296857859271468958796023484873786125390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (590194195574906226009557516409781385822296857859271468958796023484873786125390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (590194195574906226009557516409781385822296857859271468958796023484873786125390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P08AtanP3 * (q11EdgeS003G039082P08AtanDown ^ 2)) = q11EdgeS003G039082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P08AtanDown ^ 2) 3 q11EdgeS003G039082P08AtanP3 q11EdgeS003G039082P08AtanP4 q11EdgeS003G039082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9c8022ec40f2d101 : q11EdgeS003G039082P08AtanP5 = N3.frac (91990645749244392067554493456522425160269630240969648986865226585832450574799259408715895992666015625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G039082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P08AtanP5_exact : (q11EdgeS003G039082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G039082P08AtanP5 := by
  have hBridge1 : q11EdgeS003G039082P08AtanP5 = N3.frac (91990645749244392067554493456522425160269630240969648986865226585832450574799259408715895992666015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9c8022ec40f2d101
  have hBridge2 : q11EdgeS003G039082P08AtanP4 = N3.frac (590194195574906226009557516409781385822296857859271468958796023484873786125390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_587a284d791ed9a4
  have hBridge3 : q11EdgeS003G039082P08AtanDown = N3.frac (12484592365) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12484592365 : Int) * (12484592365 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (155865046520216293225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G039082P08AtanDown * q11EdgeS003G039082P08AtanDown) = N3.frac (155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P08AtanDown ^ 2) = (q11EdgeS003G039082P08AtanDown * q11EdgeS003G039082P08AtanDown) := pow_two q11EdgeS003G039082P08AtanDown
  have hBridge10 : (q11EdgeS003G039082P08AtanDown ^ 2) = N3.frac (155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (590194195574906226009557516409781385822296857859271468958796023484873786125390625 : Int) * (155865046520216293225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (91990645749244392067554493456522425160269630240969648986865226585832450574799259408715895992666015625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P08AtanP4 * (q11EdgeS003G039082P08AtanDown ^ 2)) = N3.frac (91990645749244392067554493456522425160269630240969648986865226585832450574799259408715895992666015625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (91990645749244392067554493456522425160269630240969648986865226585832450574799259408715895992666015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (91990645749244392067554493456522425160269630240969648986865226585832450574799259408715895992666015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P08AtanP4 * (q11EdgeS003G039082P08AtanDown ^ 2)) = q11EdgeS003G039082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P08AtanDown ^ 2) 4 q11EdgeS003G039082P08AtanP4 q11EdgeS003G039082P08AtanP5 q11EdgeS003G039082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d1a42d5c498f6c65 : q11EdgeS003G039082P08AtanP6 = N3.frac (14338126279130714377897436716109359174281597005874669009440196263277602744265292747445527257905492858466690183867431640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G039082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P08AtanP6_exact : (q11EdgeS003G039082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G039082P08AtanP6 := by
  have hBridge1 : q11EdgeS003G039082P08AtanP6 = N3.frac (14338126279130714377897436716109359174281597005874669009440196263277602744265292747445527257905492858466690183867431640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d1a42d5c498f6c65
  have hBridge2 : q11EdgeS003G039082P08AtanP5 = N3.frac (91990645749244392067554493456522425160269630240969648986865226585832450574799259408715895992666015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9c8022ec40f2d101
  have hBridge3 : q11EdgeS003G039082P08AtanDown = N3.frac (12484592365) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12484592365 : Int) * (12484592365 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (155865046520216293225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G039082P08AtanDown * q11EdgeS003G039082P08AtanDown) = N3.frac (155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P08AtanDown ^ 2) = (q11EdgeS003G039082P08AtanDown * q11EdgeS003G039082P08AtanDown) := pow_two q11EdgeS003G039082P08AtanDown
  have hBridge10 : (q11EdgeS003G039082P08AtanDown ^ 2) = N3.frac (155865046520216293225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (91990645749244392067554493456522425160269630240969648986865226585832450574799259408715895992666015625 : Int) * (155865046520216293225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (14338126279130714377897436716109359174281597005874669009440196263277602744265292747445527257905492858466690183867431640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P08AtanP5 * (q11EdgeS003G039082P08AtanDown ^ 2)) = N3.frac (14338126279130714377897436716109359174281597005874669009440196263277602744265292747445527257905492858466690183867431640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14338126279130714377897436716109359174281597005874669009440196263277602744265292747445527257905492858466690183867431640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (14338126279130714377897436716109359174281597005874669009440196263277602744265292747445527257905492858466690183867431640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P08AtanP5 * (q11EdgeS003G039082P08AtanDown ^ 2)) = q11EdgeS003G039082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P08AtanDown ^ 2) 5 q11EdgeS003G039082P08AtanP5 q11EdgeS003G039082P08AtanP6 q11EdgeS003G039082P08AtanP5_exact hBridge19
def q11EdgeS003G039082P08AtanSeries : QI := ⟨((12243800477341596232756458487807665954435971159452504340896800195781823305968410773683514167338506484547417655427340910557687892995214258553815414326000905 : Rat) / (1287 * 2 ^ 507)), ((12243800477832036953526359861029889341516023522084317110594537354989119465511418760015845509316396596757375763592663283774313323039416616758310697918431991 : Rat) / (1287 * 2 ^ 507))⟩
def q11EdgeS003G039082P08AtanShifted : QI := ⟨((125057021608654629091665491289543658908370596099915314631707903087309479727667366493623655168765420101764942925560396457365074404664956870543414270482158177407602049304477 : Rat) / (613689422607421875 * 2 ^ 507)), ((25011404321777697890296327117658011015051437142625618558326033618799352313093223614691052601199068916028953750259357363873015824959999439719784929441163353746103342172999 : Rat) / (122737884521484375 * 2 ^ 507))⟩
def q11EdgeS003G039082P08AtanPositive : QI := ⟨((55769053889928834371049127081091286058502667258643656545914278625455032292740696769686060776660471232850359956485386966519803704405695647498071418140501490504332343276729 : Rat) / (122737884521484375 * 2 ^ 507)), ((278845269449878032216347440627164964699972122909549078500853160793037585020272070630514024817447812915621972473648993728001486365476558669119128761729924131265118924028003 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS003G039082P08AtanValue : QI := ⟨((596178997577 : Rat) / 549755813888), ((298089498789 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_517d246727523bc6 : q11EdgeS003G039082P08AtanSeries.lo = N3.frac (12243800477341596232756458487807665954435971159452504340896800195781823305968410773683514167338506484547417655427340910557687892995214258553815414326000905) (((1287 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G039082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9fcab6fdbf1d75b9 : q11EdgeS003G039082P08AtanSeries.hi = N3.frac (12243800477832036953526359861029889341516023522084317110594537354989119465511418760015845509316396596757375763592663283774313323039416616758310697918431991) (((1287 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G039082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P08AtanSeries_exact : atser q11EdgeS003G039082P08AtanRatio = q11EdgeS003G039082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G039082P08AtanRatio q11EdgeS003G039082P08AtanDown q11EdgeS003G039082P08AtanUp q11EdgeS003G039082P08AtanH0 q11EdgeS003G039082P08AtanP6 q11EdgeS003G039082P08AtanSeries
    q11EdgeS003G039082P08AtanDown_exact q11EdgeS003G039082P08AtanUp_exact q11EdgeS003G039082P08AtanH0_exact q11EdgeS003G039082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P08AtanDown = N3.frac (12484592365) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G039082P08AtanUp = N3.frac (24969184731) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G039082P08AtanH0 = N3.frac (249608208329034383013007508996992365176425932658809074624334205384703000092355341906781040345251079523613332866976840751) (((99 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f74b79c2ab25e37d
  have hBridge7 : q11EdgeS003G039082P08AtanP6 = N3.frac (14338126279130714377897436716109359174281597005874669009440196263277602744265292747445527257905492858466690183867431640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d1a42d5c498f6c65
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (12484592365 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12484592365 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G039082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (12484592365 : Int) * (249608208329034383013007508996992365176425932658809074624334205384703000092355341906781040345251079523613332866976840751 : Int) * (((99 * 2 ^ 429 : Nat) : Int) : Int) = (3116256731945992065986679242511519690244899076860171923047678063754204962745613796436363118021078591428510852723262626671755466115 : Int) * 549755813888 * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G039082P08AtanDown * q11EdgeS003G039082P08AtanH0) = N3.frac (3116256731945992065986679242511519690244899076860171923047678063754204962745613796436363118021078591428510852723262626671755466115) (((99 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (12484592365 : Int) * (14338126279130714377897436716109359174281597005874669009440196263277602744265292747445527257905492858466690183867431640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (179005661872841175559294063179009578052278730339549752862159187192617089096557521369248302857446302032375265876331783232706298828125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G039082P08AtanDown * q11EdgeS003G039082P08AtanP6) = N3.frac (179005661872841175559294063179009578052278730339549752862159187192617089096557521369248302857446302032375265876331783232706298828125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (179005661872841175559294063179009578052278730339549752862159187192617089096557521369248302857446302032375265876331783232706298828125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (179005661872841175559294063179009578052278730339549752862159187192617089096557521369248302857446302032375265876331783232706298828125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G039082P08AtanDown * q11EdgeS003G039082P08AtanP6) / (13 : Rat)) = N3.frac (179005661872841175559294063179009578052278730339549752862159187192617089096557521369248302857446302032375265876331783232706298828125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : ((3116256731945992065986679242511519690244899076860171923047678063754204962745613796436363118021078591428510852723262626671755466115 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (179005661872841175559294063179009578052278730339549752862159187192617089096557521369248302857446302032375265876331783232706298828125 : Int) * ((99 * 2 ^ 429 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (12243800477341596232756458487807665954435971159452504340896800195781823305968410773683514167338506484547417655427340910557687892995214258553815414326000905 : Int) * ((99 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G039082P08AtanDown * q11EdgeS003G039082P08AtanH0) - ((q11EdgeS003G039082P08AtanDown * q11EdgeS003G039082P08AtanP6) / (13 : Rat))) = N3.frac (12243800477341596232756458487807665954435971159452504340896800195781823305968410773683514167338506484547417655427340910557687892995214258553815414326000905) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt37 : ((3116256731945992065986679242511519690244899076860171923047678063754204962745613796436363118021078591428510852723262626671755466115 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (179005661872841175559294063179009578052278730339549752862159187192617089096557521369248302857446302032375265876331783232706298828125 : Int) * ((99 * 2 ^ 429 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (12243800477341596232791901608858488507196711383961948237351151384389054157035118292747652350979624873778528819393115278360098195638727951633891261493969655 : Int) * ((99 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G039082P08AtanDown * q11EdgeS003G039082P08AtanH0) + ((q11EdgeS003G039082P08AtanDown * q11EdgeS003G039082P08AtanP6) / (13 : Rat))) = N3.frac (12243800477341596232791901608858488507196711383961948237351151384389054157035118292747652350979624873778528819393115278360098195638727951633891261493969655) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((24969184731 : Int) * 549755813888 - (12484592365 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G039082P08AtanUp - q11EdgeS003G039082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt47 : ((12243800477341596232791901608858488507196711383961948237351151384389054157035118292747652350979624873778528819393115278360098195638727951633891261493969655 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 507 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (12243800477832036953526359861029889341516023522084317110594537354989119465511418760015845509316396596757375763592663283774313323039416616758310697918431991 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G039082P08AtanDown * q11EdgeS003G039082P08AtanH0) + ((q11EdgeS003G039082P08AtanDown * q11EdgeS003G039082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G039082P08AtanUp - q11EdgeS003G039082P08AtanDown)) = N3.frac (12243800477832036953526359861029889341516023522084317110594537354989119465511418760015845509316396596757375763592663283774313323039416616758310697918431991) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G039082P08AtanSeries.lo = N3.frac (12243800477341596232756458487807665954435971159452504340896800195781823305968410773683514167338506484547417655427340910557687892995214258553815414326000905) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_517d246727523bc6
  have hBridge52 : q11EdgeS003G039082P08AtanSeries.hi = N3.frac (12243800477832036953526359861029889341516023522084317110594537354989119465511418760015845509316396596757375763592663283774313323039416616758310697918431991) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9fcab6fdbf1d75b9
  have hInt53 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt54 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (12243800477341596232756458487807665954435971159452504340896800195781823305968410773683514167338506484547417655427340910557687892995214258553815414326000905 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) = (12243800477341596232756458487807665954435971159452504340896800195781823305968410773683514167338506484547417655427340910557687892995214258553815414326000905 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G039082P08AtanDown * q11EdgeS003G039082P08AtanH0) - ((q11EdgeS003G039082P08AtanDown * q11EdgeS003G039082P08AtanP6) / (13 : Rat))) = q11EdgeS003G039082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt58 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (12243800477832036953526359861029889341516023522084317110594537354989119465511418760015845509316396596757375763592663283774313323039416616758310697918431991 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) = (12243800477832036953526359861029889341516023522084317110594537354989119465511418760015845509316396596757375763592663283774313323039416616758310697918431991 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G039082P08AtanDown * q11EdgeS003G039082P08AtanH0) + ((q11EdgeS003G039082P08AtanDown * q11EdgeS003G039082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G039082P08AtanUp - q11EdgeS003G039082P08AtanDown)) = q11EdgeS003G039082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_42bb0cb3e592a09f : q11EdgeS003G039082P08AtanShifted.lo = N3.frac (125057021608654629091665491289543658908370596099915314631707903087309479727667366493623655168765420101764942925560396457365074404664956870543414270482158177407602049304477) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G039082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_768ed34e7b047f3a : q11EdgeS003G039082P08AtanShifted.hi = N3.frac (25011404321777697890296327117658011015051437142625618558326033618799352313093223614691052601199068916028953750259357363873015824959999439719784929441163353746103342172999) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G039082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P08AtanShifted_exact : atanS q11EdgeS003G039082P08AtanReduced = q11EdgeS003G039082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G039082P08AtanReduced q11EdgeS003G039082P08AtanRatio q11EdgeS003G039082P08AtanIndex q11EdgeS003G039082P08AtanSeries q11EdgeS003G039082P08AtanShifted
    q11EdgeS003G039082P08AtanIndex_exact q11EdgeS003G039082P08AtanRatio_exact q11EdgeS003G039082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G039082P08AtanSeries.lo = N3.frac (12243800477341596232756458487807665954435971159452504340896800195781823305968410773683514167338506484547417655427340910557687892995214258553815414326000905) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_517d246727523bc6
  have hBridge9 : q11EdgeS003G039082P08AtanSeries.hi = N3.frac (12243800477832036953526359861029889341516023522084317110594537354989119465511418760015845509316396596757375763592663283774313323039416616758310697918431991) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9fcab6fdbf1d75b9
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt12 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((463647609000806116214 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) + (12243800477341596232756458487807665954435971159452504340896800195781823305968410773683514167338506484547417655427340910557687892995214258553815414326000905 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (125057021608654629091665491289543658908370596099915314631707903087309479727667366493623655168765420101764942925560396457365074404664956870543414270482158177407602049304477 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS003G039082P08AtanSeries.lo) = N3.frac (125057021608654629091665491289543658908370596099915314631707903087309479727667366493623655168765420101764942925560396457365074404664956870543414270482158177407602049304477) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt17 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt18 : ((463647609000806116215 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) + (12243800477832036953526359861029889341516023522084317110594537354989119465511418760015845509316396596757375763592663283774313323039416616758310697918431991 : Int) * 1000000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (25011404321777697890296327117658011015051437142625618558326033618799352313093223614691052601199068916028953750259357363873015824959999439719784929441163353746103342172999 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS003G039082P08AtanSeries.hi) = N3.frac (25011404321777697890296327117658011015051437142625618558326033618799352313093223614691052601199068916028953750259357363873015824959999439719784929441163353746103342172999) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G039082P08AtanShifted.lo = N3.frac (125057021608654629091665491289543658908370596099915314631707903087309479727667366493623655168765420101764942925560396457365074404664956870543414270482158177407602049304477) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_42bb0cb3e592a09f
  have hBridge21 : q11EdgeS003G039082P08AtanShifted.hi = N3.frac (25011404321777697890296327117658011015051437142625618558326033618799352313093223614691052601199068916028953750259357363873015824959999439719784929441163353746103342172999) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_768ed34e7b047f3a
  have hInt22 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (125057021608654629091665491289543658908370596099915314631707903087309479727667366493623655168765420101764942925560396457365074404664956870543414270482158177407602049304477 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (125057021608654629091665491289543658908370596099915314631707903087309479727667366493623655168765420101764942925560396457365074404664956870543414270482158177407602049304477 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS003G039082P08AtanSeries.lo) = q11EdgeS003G039082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt27 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt28 : (25011404321777697890296327117658011015051437142625618558326033618799352313093223614691052601199068916028953750259357363873015824959999439719784929441163353746103342172999 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (25011404321777697890296327117658011015051437142625618558326033618799352313093223614691052601199068916028953750259357363873015824959999439719784929441163353746103342172999 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS003G039082P08AtanSeries.hi) = q11EdgeS003G039082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G039082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ec52b6fd56d284a5 : q11EdgeS003G039082P08AtanPositive.lo = N3.frac (55769053889928834371049127081091286058502667258643656545914278625455032292740696769686060776660471232850359956485386966519803704405695647498071418140501490504332343276729) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G039082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8b2f88c8a4b19457 : q11EdgeS003G039082P08AtanPositive.hi = N3.frac (278845269449878032216347440627164964699972122909549078500853160793037585020272070630514024817447812915621972473648993728001486365476558669119128761729924131265118924028003) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G039082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P08AtanPositive_exact : atanP q11EdgeS003G039082P08AtanMagnitude = q11EdgeS003G039082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G039082P08AtanMagnitude q11EdgeS003G039082P08AtanReduced q11EdgeS003G039082P08AtanShifted q11EdgeS003G039082P08AtanPositive
    q11EdgeS003G039082P08AtanReduced_exact q11EdgeS003G039082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P08AtanMagnitude = N3.frac (5354083639119660310991) (2830772015650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt7 : (1 : Int) * 2830772015650000000000 < (5354083639119660310991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2523311623469660310990 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G039082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G039082P08AtanShifted.lo = N3.frac (125057021608654629091665491289543658908370596099915314631707903087309479727667366493623655168765420101764942925560396457365074404664956870543414270482158177407602049304477) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_42bb0cb3e592a09f
  have hBridge24 : q11EdgeS003G039082P08AtanShifted.hi = N3.frac (25011404321777697890296327117658011015051437142625618558326033618799352313093223614691052601199068916028953750259357363873015824959999439719784929441163353746103342172999) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_768ed34e7b047f3a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt32 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) - (25011404321777697890296327117658011015051437142625618558326033618799352313093223614691052601199068916028953750259357363873015824959999439719784929441163353746103342172999 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (55769053889928834371049127081091286058502667258643656545914278625455032292740696769686060776660471232850359956485386966519803704405695647498071418140501490504332343276729 : Int) * 100000000000000000000 * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G039082P08AtanShifted.hi) = N3.frac (55769053889928834371049127081091286058502667258643656545914278625455032292740696769686060776660471232850359956485386966519803704405695647498071418140501490504332343276729) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (125057021608654629091665491289543658908370596099915314631707903087309479727667366493623655168765420101764942925560396457365074404664956870543414270482158177407602049304477 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (278845269449878032216347440627164964699972122909549078500853160793037585020272070630514024817447812915621972473648993728001486365476558669119128761729924131265118924028003 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G039082P08AtanShifted.lo) = N3.frac (278845269449878032216347440627164964699972122909549078500853160793037585020272070630514024817447812915621972473648993728001486365476558669119128761729924131265118924028003) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G039082P08AtanPositive.lo = N3.frac (55769053889928834371049127081091286058502667258643656545914278625455032292740696769686060776660471232850359956485386966519803704405695647498071418140501490504332343276729) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ec52b6fd56d284a5
  have hBridge46 : q11EdgeS003G039082P08AtanPositive.hi = N3.frac (278845269449878032216347440627164964699972122909549078500853160793037585020272070630514024817447812915621972473648993728001486365476558669119128761729924131265118924028003) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8b2f88c8a4b19457
  have hInt47 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (55769053889928834371049127081091286058502667258643656545914278625455032292740696769686060776660471232850359956485386966519803704405695647498071418140501490504332343276729 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (55769053889928834371049127081091286058502667258643656545914278625455032292740696769686060776660471232850359956485386966519803704405695647498071418140501490504332343276729 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G039082P08AtanShifted.hi) = q11EdgeS003G039082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (278845269449878032216347440627164964699972122909549078500853160793037585020272070630514024817447812915621972473648993728001486365476558669119128761729924131265118924028003 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (278845269449878032216347440627164964699972122909549078500853160793037585020272070630514024817447812915621972473648993728001486365476558669119128761729924131265118924028003 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G039082P08AtanShifted.lo) = q11EdgeS003G039082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G039082P08AtanValue_exact : atanI q11EdgeS003G039082P08AtanArgument = q11EdgeS003G039082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G039082P08AtanArgument q11EdgeS003G039082P08AtanMagnitude q11EdgeS003G039082P08AtanPositive q11EdgeS003G039082P08AtanValue
    q11EdgeS003G039082P08AtanMagnitude_exact q11EdgeS003G039082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P08AtanArgument = N3.frac (5354083639119660310991) (2830772015650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt7 : (0 : Int) * 2830772015650000000000 ≤ (5354083639119660310991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5354083639119660310991 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G039082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G039082P08AtanPositive.lo = N3.frac (55769053889928834371049127081091286058502667258643656545914278625455032292740696769686060776660471232850359956485386966519803704405695647498071418140501490504332343276729) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ec52b6fd56d284a5
  have hBridge10 : q11EdgeS003G039082P08AtanPositive.hi = N3.frac (278845269449878032216347440627164964699972122909549078500853160793037585020272070630514024817447812915621972473648993728001486365476558669119128761729924131265118924028003) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8b2f88c8a4b19457
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1192357995154 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) ≤ (55769053889928834371049127081091286058502667258643656545914278625455032292740696769686060776660471232850359956485386966519803704405695647498071418140501490504332343276729 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4061589004052468557500847214301765934268669501830456502719268951162361295761140021627474220744323224633301858870247274455027883379705840918872988918261936280712410824704 rfl
  have hInt13 : (55769053889928834371049127081091286058502667258643656545914278625455032292740696769686060776660471232850359956485386966519803704405695647498071418140501490504332343276729 : Int) * 1099511627776 < ((1192357995154 : Int)+1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 47364847914433061065387032910418938520111436861175212248074139138922162580860150897986400398682418111465223073651356868475423888770617655902828854435338063719287589175295 rfl
  have hBridge14 : (rdn q11EdgeS003G039082P08AtanPositive.lo) = N3.frac (1192357995154) 1099511627776 := root129_rdn_cert (1192357995154 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1192357995156 : Int)-1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) < (278845269449878032216347440627164964699972122909549078500853160793037585020272070630514024817447812915621972473648993728001486365476558669119128761729924131265118924028003 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20307946735163706845912073624219415555159258653557698892715533082883256852489042923266450260615403502462487393851156854718132478870326687276346497253602368251257136611327 rfl
  have hInt17 : (278845269449878032216347440627164964699972122909549078500853160793037585020272070630514024817447812915621972473648993728001486365476558669119128761729924131265118924028003 : Int) * 1099511627776 ≤ (1192357995156 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 236824237857263941268527326999384106716741273161470644861251507367539362530617411674802922836518303178030137268756863859934126381881290796832162719514397631748742863388672 rfl
  have hBridge18 : (rup q11EdgeS003G039082P08AtanPositive.hi) = N3.frac (1192357995156) 1099511627776 := root129_rup_cert (1192357995156 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G039082P08AtanValue.lo = N3.frac (596178997577) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G039082P08AtanValue.hi = N3.frac (298089498789) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1192357995154 : Int) * 549755813888 = (596178997577 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G039082P08AtanPositive.lo) = q11EdgeS003G039082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1192357995156 : Int) * 274877906944 = (298089498789 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G039082P08AtanPositive.hi) = q11EdgeS003G039082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G039082P08 : EV := ⟨⟨((-326539518471 : Rat) / 1099511627776), ((-81634879615 : Rat) / 274877906944)⟩, ⟨((291027186343 : Rat) / 2199023255552), ((36378398295 : Rat) / 274877906944)⟩, ⟨((596178997577 : Rat) / 549755813888), ((298089498789 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G039082P08AtU_exact : edge q11EdgeS003G039082P08U q11EdgeS003G039082Y = q11EdgeS003G039082P08 := by
  refine q11Edge082_exact q11EdgeS003G039082P08U q11EdgeS003G039082Y q11EdgeS003G039082P08LogArgument q11EdgeS003G039082P08AtanArgument q11EdgeS003G039082P08LogValue q11EdgeS003G039082P08AtanValue q11EdgeS003G039082P08
    q11EdgeS003G039082P08LogArgument_exact q11EdgeS003G039082P08AtanArgument_exact q11EdgeS003G039082P08LogValue_exact q11EdgeS003G039082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P08U = N3.frac (5354083639119660310991) (5305610884788130045000) := rfl
  have hBridge5 : q11EdgeS003G039082Y = N3.frac (566154403130000000) (1061122176957626009) := rfl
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
  have hInt17 : 0 < (5305610884788130045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5305610884788130044999 rfl
  have hInt18 : (0 : Int) * 5305610884788130045000 ≤ (5354083639119660310991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5354083639119660310991 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G039082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1061122176957626009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061122176957626008 rfl
  have hInt22 : (0 : Int) * 1061122176957626009 ≤ (566154403130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 566154403130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G039082P08LogValue.lo = N3.frac (291027186343) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G039082P08LogValue.hi = N3.frac (36378398295) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (291027186343 : Int) * (2199023255552 : Int) = (291027186343 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P08LogValue.lo) = N3.frac (291027186343) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (36378398295 : Int) * (274877906944 : Int) = (36378398295 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P08LogValue.hi) = N3.frac (36378398295) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G039082P08AtanValue.lo = N3.frac (596178997577) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G039082P08AtanValue.hi = N3.frac (298089498789) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((291027186343 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1907996069209 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1907996069209) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11667161720558920925322244259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5354083639119660310991 : Int) * (-1907996069209 : Int) * (11667161720558920925322244259840000 : Int) = (-10215570537656529974562154499376119 : Int) * 5305610884788130045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P08LogValue.lo) - (1 : Rat))) = N3.frac (-10215570537656529974562154499376119) (11667161720558920925322244259840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4557485047093328486454001664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (566154403130000000 : Int) * (596178997577 : Int) * (4557485047093328486454001664 : Int) = (2636948160405063681375078125 : Int) * 1061122176957626009 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G039082Y * q11EdgeS003G039082P08AtanValue.lo) = N3.frac (2636948160405063681375078125) (4557485047093328486454001664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11667161720558920925322244259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4557485047093328486454001664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11667161720558920925322244259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10215570537656529974562154499376119 : Int) * 4557485047093328486454001664 + (2636948160405063681375078125 : Int) * 11667161720558920925322244259840000) * (11667161720558920925322244259840000 : Int) = (-3464983247019566950241954499376119 : Int) * 11667161720558920925322244259840000 * 4557485047093328486454001664 := rfl
  have hBridge57 : ((q11EdgeS003G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P08AtanValue.lo)) = N3.frac (-3464983247019566950241954499376119) (11667161720558920925322244259840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((36378398295 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-238499508649 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P08LogValue.hi) - (1 : Rat)) = N3.frac (-238499508649) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1458395215069865115665280532480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5354083639119660310991 : Int) * (-238499508649 : Int) * (1458395215069865115665280532480000 : Int) = (-1276946317195688819087140034261159 : Int) * 5305610884788130045000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS003G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P08LogValue.hi) - (1 : Rat))) = N3.frac (-1276946317195688819087140034261159) (1458395215069865115665280532480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2278742523546664243227000832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (566154403130000000 : Int) * (298089498789 : Int) * (2278742523546664243227000832 : Int) = (1318474080204743381324765625 : Int) * 1061122176957626009 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G039082Y * q11EdgeS003G039082P08AtanValue.hi) = N3.frac (1318474080204743381324765625) (2278742523546664243227000832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1458395215069865115665280532480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2278742523546664243227000832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1458395215069865115665280532480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1276946317195688819087140034261159 : Int) * 2278742523546664243227000832 + (1318474080204743381324765625 : Int) * 1458395215069865115665280532480000) * (1458395215069865115665280532480000 : Int) = (-433122905864653055039290034261159 : Int) * 1458395215069865115665280532480000 * 2278742523546664243227000832 := rfl
  have hBridge77 : ((q11EdgeS003G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P08AtanValue.hi)) = N3.frac (-433122905864653055039290034261159) (1458395215069865115665280532480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11667161720558920925322244259840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-326539518471 : Int) * 11667161720558920925322244259840000 ≤ (-3464983247019566950241954499376119 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7539941954948002456433625353158656 rfl
  have hInt80 : (-3464983247019566950241954499376119 : Int) * 1099511627776 < ((-326539518471 : Int)+1) * 11667161720558920925322244259840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4127219765610918468888618906681343 rfl
  have hBridge81 : (rdn ((q11EdgeS003G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P08AtanValue.lo))) = N3.frac (-326539518471) 1099511627776 := root129_rdn_cert (-326539518471 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1458395215069865115665280532480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-326539518460 : Int)-1) * 1458395215069865115665280532480000 < (-433122905864653055039290034261159 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 424388053821667526635128530927615 rfl
  have hInt84 : (-433122905864653055039290034261159 : Int) * 1099511627776 ≤ (-326539518460 : Int) * 1458395215069865115665280532480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1034007161248197589030152001552384 rfl
  have hBridge85 : (rup ((q11EdgeS003G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P08AtanValue.hi))) = N3.frac (-326539518460) 1099511627776 := root129_rup_cert (-326539518460 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G039082P08.g.lo = N3.frac (-326539518471) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-326539518471 : Int) * 1099511627776 = (-326539518471 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P08AtanValue.lo))) = q11EdgeS003G039082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G039082P08.g.hi = N3.frac (-81634879615) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-326539518460 : Int) * 274877906944 = (-81634879615 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P08AtanValue.hi))) = q11EdgeS003G039082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G039082P08.l.lo = N3.frac (291027186343) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (291027186343 : Int) * 2199023255552 = (291027186343 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P08LogValue.lo) = q11EdgeS003G039082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G039082P08.l.hi = N3.frac (36378398295) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (36378398295 : Int) * 274877906944 = (36378398295 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P08LogValue.hi) = q11EdgeS003G039082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G039082P08.a.lo = N3.frac (596178997577) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (596178997577 : Int) * 549755813888 = (596178997577 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G039082P08AtanValue.lo = q11EdgeS003G039082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G039082P08.a.hi = N3.frac (298089498789) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (298089498789 : Int) * 274877906944 = (298089498789 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G039082P08AtanValue.hi = q11EdgeS003G039082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G039082P08_exact : edge (q11EdgeS003G039082X - pinnedEdge 8) q11EdgeS003G039082Y = q11EdgeS003G039082P08 := by
  rw [q11EdgeS003G039082P08U_exact]
  exact q11EdgeS003G039082P08AtU_exact

end Li2Lean.P0.Q11Data
end
