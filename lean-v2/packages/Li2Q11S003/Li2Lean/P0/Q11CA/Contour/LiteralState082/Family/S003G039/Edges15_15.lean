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
def q11EdgeS003G039082E2U : Rat := ((1374875475528562777241 : Rat) / 5305610884788130045000)
def q11EdgeS003G039082E2LogArgument : Rat := ((9903552777797055469054956738434718987572081 : Rat) / 28149506860782284146139968527831702025000000)
def q11EdgeS003G039082E2AtanArgument : Rat := ((1374875475528562777241 : Rat) / 2830772015650000000000)
theorem q11EdgeS003G039082E2U_exact : q11EdgeS003G039082X - 2 = q11EdgeS003G039082E2U := by
  have hBridge1 : q11EdgeS003G039082X = N3.frac (11986097245104822867241) (5305610884788130045000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11986097245104822867241 : Int) * 1 - (2 : Int) * 5305610884788130045000) * (5305610884788130045000 : Int) = (1374875475528562777241 : Int) * 5305610884788130045000 * 1 := rfl
  have hBridge7 : (q11EdgeS003G039082X - (2 : Rat)) = N3.frac (1374875475528562777241) (5305610884788130045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G039082E2U = N3.frac (1374875475528562777241) (5305610884788130045000) := rfl
  have hInt9 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1374875475528562777241 : Int) * 5305610884788130045000 = (1374875475528562777241 : Int) * 5305610884788130045000 := rfl
  have hBridge12 : (q11EdgeS003G039082X - (2 : Rat)) = q11EdgeS003G039082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G039082E2LogArgument_exact : q11EdgeS003G039082E2U ^ 2 + q11EdgeS003G039082Y ^ 2 = q11EdgeS003G039082E2LogArgument := by
  have hBridge1 : q11EdgeS003G039082E2U = N3.frac (1374875475528562777241) (5305610884788130045000) := rfl
  have hInt2 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1374875475528562777241 : Int) * (1374875475528562777241 : Int) * (28149506860782284146139968527831702025000000 : Int) = (1890282573209891624132456738434718987572081 : Int) * 5305610884788130045000 * 5305610884788130045000 := rfl
  have hBridge6 : (q11EdgeS003G039082E2U * q11EdgeS003G039082E2U) = N3.frac (1890282573209891624132456738434718987572081) (28149506860782284146139968527831702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082E2U ^ 2) = (q11EdgeS003G039082E2U * q11EdgeS003G039082E2U) := pow_two q11EdgeS003G039082E2U
  have hBridge8 : (q11EdgeS003G039082E2U ^ 2) = N3.frac (1890282573209891624132456738434718987572081) (28149506860782284146139968527831702025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1890282573209891624132456738434718987572081 : Int) * 1125980274431291365845598741113268081 + (320530808183486553796900000000000000 : Int) * 28149506860782284146139968527831702025000000) * (28149506860782284146139968527831702025000000 : Int) = (9903552777797055469054956738434718987572081 : Int) * 28149506860782284146139968527831702025000000 * 1125980274431291365845598741113268081 := rfl
  have hBridge21 : ((q11EdgeS003G039082E2U ^ 2) + (q11EdgeS003G039082Y ^ 2)) = N3.frac (9903552777797055469054956738434718987572081) (28149506860782284146139968527831702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G039082E2LogArgument = N3.frac (9903552777797055469054956738434718987572081) (28149506860782284146139968527831702025000000) := rfl
  have hInt23 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9903552777797055469054956738434718987572081 : Int) * 28149506860782284146139968527831702025000000 = (9903552777797055469054956738434718987572081 : Int) * 28149506860782284146139968527831702025000000 := rfl
  have hBridge26 : ((q11EdgeS003G039082E2U ^ 2) + (q11EdgeS003G039082Y ^ 2)) = q11EdgeS003G039082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G039082E2AtanArgument_exact : q11EdgeS003G039082E2U / q11EdgeS003G039082Y = q11EdgeS003G039082E2AtanArgument := by
  have hBridge1 : q11EdgeS003G039082E2U = N3.frac (1374875475528562777241) (5305610884788130045000) := rfl
  have hBridge2 : q11EdgeS003G039082Y = N3.frac (566154403130000000) (1061122176957626009) := rfl
  have hInt3 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (566154403130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1374875475528562777241 : Int) * 1061122176957626009 * (2830772015650000000000 : Int) = (1374875475528562777241 : Int) * 5305610884788130045000 * (566154403130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G039082E2U / q11EdgeS003G039082Y) = N3.frac (1374875475528562777241) (2830772015650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G039082E2AtanArgument = N3.frac (1374875475528562777241) (2830772015650000000000) := rfl
  have hInt10 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1374875475528562777241 : Int) * 2830772015650000000000 = (1374875475528562777241 : Int) * 2830772015650000000000 := rfl
  have hBridge13 : (q11EdgeS003G039082E2U / q11EdgeS003G039082Y) = q11EdgeS003G039082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G039082E2LogK : Int := -1
def q11EdgeS003G039082E2LogDown : Rat := ((773659836339 : Rat) / 1099511627776)
def q11EdgeS003G039082E2LogUp : Rat := ((193414959085 : Rat) / 274877906944)
def q11EdgeS003G039082E2LogY : Rat := ((-325851791437 : Rat) / 1873171464115)
theorem q11EdgeS003G039082E2LogK_exact : logRed q11EdgeS003G039082E2LogArgument = q11EdgeS003G039082E2LogK := by
  have hBridge1 : q11EdgeS003G039082E2LogArgument = N3.frac (9903552777797055469054956738434718987572081) (28149506860782284146139968527831702025000000) := rfl
  have hInt2 : (28149506860782284146139968527831702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5282534945925535997477166389852961759202321 : Int) * 9903552777797055469054956738434718987572081 + (-1858500182481597654666648838858095744394042 : Int) * 28149506860782284146139968527831702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G039082E2LogArgument.num = (9903552777797055469054956738434718987572081 : Int) ∧ q11EdgeS003G039082E2LogArgument.den = (28149506860782284146139968527831702025000000 : Nat) := N3.canonical hInt2 (5282534945925535997477166389852961759202321) (-1858500182481597654666648838858095744394042) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 9903552777797055469054956738434718987572081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9903552777797055469054956738434718987572081 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9903552777797055469054956738434718987572081 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 28149506860782284146139968527831702025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (28149506860782284146139968527831702025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 28149506860782284146139968527831702025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7037376715195571036534992131957925506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9903552777797055469054956738434718987572081 : Int) * 4 * (7037376715195571036534992131957925506250000 : Int) = (9903552777797055469054956738434718987572081 : Int) * 28149506860782284146139968527831702025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G039082E2LogArgument / pow2z (-2 : Int)) = N3.frac (9903552777797055469054956738434718987572081) (7037376715195571036534992131957925506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (7037376715195571036534992131957925506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7037376715195571036534992131957925506249999 rfl
  have hInt42 : (4 : Int) * 7037376715195571036534992131957925506250000 < (9903552777797055469054956738434718987572081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1561151472608882261024901687472454937716242 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G039082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (142 : Int) - 144 = -2 := rfl
  have he : (Nat.log2 q11EdgeS003G039082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G039082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9903552777797055469054956738434718987572081 : Int) - (Nat.log2 28149506860782284146139968527831702025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS003G039082E2LogArgument (-2) he hBridge43
theorem q11EdgeS003G039082E2LogDown_exact : rdn (q11EdgeS003G039082E2LogArgument / pow2z q11EdgeS003G039082E2LogK) = q11EdgeS003G039082E2LogDown := by
  have hInt1 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt2 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS003G039082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS003G039082E2LogK]
  have hBridge9 : pow2z q11EdgeS003G039082E2LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G039082E2LogArgument = N3.frac (9903552777797055469054956738434718987572081) (28149506860782284146139968527831702025000000) := rfl
  have hInt11 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14074753430391142073069984263915851012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9903552777797055469054956738434718987572081 : Int) * 2 * (14074753430391142073069984263915851012500000 : Int) = (9903552777797055469054956738434718987572081 : Int) * 28149506860782284146139968527831702025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS003G039082E2LogArgument / pow2z q11EdgeS003G039082E2LogK) = N3.frac (9903552777797055469054956738434718987572081) (14074753430391142073069984263915851012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (14074753430391142073069984263915851012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (773659836339 : Int) * 14074753430391142073069984263915851012500000 ≤ (9903552777797055469054956738434718987572081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12977085153757474963175058739856051204221856 rfl
  have hInt19 : (9903552777797055469054956738434718987572081 : Int) * 1099511627776 < ((773659836339 : Int)+1) * 14074753430391142073069984263915851012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1097668276633667109894925524059799808278143 rfl
  have hBridge20 : (rdn (q11EdgeS003G039082E2LogArgument / pow2z q11EdgeS003G039082E2LogK)) = N3.frac (773659836339) 1099511627776 := root129_rdn_cert (773659836339 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS003G039082E2LogDown = N3.frac (773659836339) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (773659836339 : Int) * 1099511627776 = (773659836339 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS003G039082E2LogArgument / pow2z q11EdgeS003G039082E2LogK)) = q11EdgeS003G039082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS003G039082E2LogUp_exact : rup (q11EdgeS003G039082E2LogArgument / pow2z q11EdgeS003G039082E2LogK) = q11EdgeS003G039082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := rfl
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS003G039082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS003G039082E2LogK]
  have hBridge16 : pow2z q11EdgeS003G039082E2LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS003G039082E2LogArgument = N3.frac (9903552777797055469054956738434718987572081) (28149506860782284146139968527831702025000000) := rfl
  have hInt18 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14074753430391142073069984263915851012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9903552777797055469054956738434718987572081 : Int) * 2 * (14074753430391142073069984263915851012500000 : Int) = (9903552777797055469054956738434718987572081 : Int) * 28149506860782284146139968527831702025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G039082E2LogArgument / pow2z q11EdgeS003G039082E2LogK) = N3.frac (9903552777797055469054956738434718987572081) (14074753430391142073069984263915851012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (14074753430391142073069984263915851012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((773659836340 : Int)-1) * 14074753430391142073069984263915851012500000 < (9903552777797055469054956738434718987572081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12977085153757474963175058739856051204221855 rfl
  have hInt26 : (9903552777797055469054956738434718987572081 : Int) * 1099511627776 ≤ (773659836340 : Int) * 14074753430391142073069984263915851012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1097668276633667109894925524059799808278144 rfl
  have hBridge27 : (rup (q11EdgeS003G039082E2LogArgument / pow2z q11EdgeS003G039082E2LogK)) = N3.frac (773659836340) 1099511627776 := root129_rup_cert (773659836340 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS003G039082E2LogUp = N3.frac (193414959085) (274877906944) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (773659836340 : Int) * 274877906944 = (193414959085 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS003G039082E2LogArgument / pow2z q11EdgeS003G039082E2LogK)) = q11EdgeS003G039082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS003G039082E2LogY_exact : logCoordinate q11EdgeS003G039082E2LogDown = q11EdgeS003G039082E2LogY := by
  have hBridge1 : q11EdgeS003G039082E2LogDown = N3.frac (773659836339) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((773659836339 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-325851791437 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G039082E2LogDown - (1 : Rat)) = N3.frac (-325851791437) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((773659836339 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1873171464115 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G039082E2LogDown + (1 : Rat)) = N3.frac (1873171464115) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1873171464115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1873171464115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-325851791437 : Int) * 1099511627776 * (1873171464115 : Int) = (-325851791437 : Int) * 1099511627776 * (1873171464115 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G039082E2LogDown - (1 : Rat)) / (q11EdgeS003G039082E2LogDown + (1 : Rat))) = N3.frac (-325851791437) (1873171464115) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G039082E2LogDown = ((q11EdgeS003G039082E2LogDown - (1 : Rat)) / (q11EdgeS003G039082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G039082E2LogDown = N3.frac (-325851791437) (1873171464115) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G039082E2LogY = N3.frac (-325851791437) (1873171464115) := rfl
  have hInt23 : (1873171464115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1873171464115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-325851791437 : Int) * 1873171464115 = (-325851791437 : Int) * 1873171464115 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G039082E2LogDown = q11EdgeS003G039082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G039082E2LogH0 : Rat := ((53192427156385064576710984038585515100690277970118491106058454360726500540442797929687477226310443231982103303962001834930116 : Rat) / 52651473012488962150144917450439720756591934166435695660647300683505880156466795908775468269572927581650479864024289560546875)
def q11EdgeS003G039082E2LogH1 : Rat := ((5094718890212404944362868507592154704661988261067479993519585249756183483902618666715959823193269089 : Rat) / 15005672356780635532888604952293838611104379945674045451797875194597615854337901684752317378913671875)
def q11EdgeS003G039082E2LogH2 : Rat := ((874257279439847422862037880109266333331418728004863152954565483735725645856 : Rat) / 4276617347925669631686625417472795265332571548142340226326782865200165796875)
def q11EdgeS003G039082E2LogH3 : Rat := ((178319067926440655135695044364384265580282279427049 : Rat) / 1218836151138159717555376228220403633298522871161875)
def q11EdgeS003G039082E2LogH4 : Rat := ((39552099183566379378790196 : Rat) / 347368362063498540540589275)
def q11EdgeS003G039082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G039082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G039082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G039082E2LogP1 : Rat := ((106179389982702146524969 : Rat) / 3508771333974732732733225)
def q11EdgeS003G039082E2LogP2 : Rat := ((11274062857098748939722872112663642042540450961 : Rat) / 12311476274122825429852285133539430639379018900625)
def q11EdgeS003G039082E2LogP3 : Rat := ((1197073116793385244812537811256928877127148352316686779612880306545209 : Rat) / 43198155029552218501885105226997931973056278264064042690169523890910765625)
def q11EdgeS003G039082E2LogP4 : Rat := ((127104493305813605956005280070580963602136814521300233142207400781848260987009891965245823521 : Rat) / 151572448048289247806955605578725642536407878239131772240382577723208240952908097825780983625390625)
def q11EdgeS003G039082E2LogP5 : Rat := ((13495877563271737232886985113892596808115206332218541937532995127874768660149088165174609455826432835727110793995849 : Rat) / 531833060732211738890352701519593138955474082489249451117649501853594749055220160694701699692655834158085655192164541015625)
def q11EdgeS003G039082E2LogP6 : Rat := ((1432984046949429751021795093864554011012779835066541929061511446040827805225817331152714158943370970483119297451427982334571353805160853681 : Rat) / 1866080597957227631749934753957494033234105455496984312858160344696210499640217363613273864839405109520931772418586872310758587664086056523681640625)
theorem q11EdgeS003G039082E2LogH6_exact : hsum (q11EdgeS003G039082E2LogY ^ 2) 6 0 = q11EdgeS003G039082E2LogH6 := by
  have hBridge1 : q11EdgeS003G039082E2LogY = N3.frac (-325851791437) (1873171464115) := rfl
  have hInt2 : (1873171464115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1873171464115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3508771333974732732733225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-325851791437 : Int) * (-325851791437 : Int) * (3508771333974732732733225 : Int) = (106179389982702146524969 : Int) * 1873171464115 * 1873171464115 := rfl
  have hBridge6 : (q11EdgeS003G039082E2LogY * q11EdgeS003G039082E2LogY) = N3.frac (106179389982702146524969) (3508771333974732732733225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082E2LogY ^ 2) = (q11EdgeS003G039082E2LogY * q11EdgeS003G039082E2LogY) := pow_two q11EdgeS003G039082E2LogY
  have hBridge8 : (q11EdgeS003G039082E2LogY ^ 2) = N3.frac (106179389982702146524969) (3508771333974732732733225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G039082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G039082E2LogH5_exact : hsum (q11EdgeS003G039082E2LogY ^ 2) 5 1 = q11EdgeS003G039082E2LogH5 := by
  have hBridge1 : q11EdgeS003G039082E2LogY = N3.frac (-325851791437) (1873171464115) := rfl
  have hInt2 : (1873171464115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1873171464115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3508771333974732732733225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-325851791437 : Int) * (-325851791437 : Int) * (3508771333974732732733225 : Int) = (106179389982702146524969 : Int) * 1873171464115 * 1873171464115 := rfl
  have hBridge6 : (q11EdgeS003G039082E2LogY * q11EdgeS003G039082E2LogY) = N3.frac (106179389982702146524969) (3508771333974732732733225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082E2LogY ^ 2) = (q11EdgeS003G039082E2LogY * q11EdgeS003G039082E2LogY) := pow_two q11EdgeS003G039082E2LogY
  have hBridge8 : (q11EdgeS003G039082E2LogY ^ 2) = N3.frac (106179389982702146524969) (3508771333974732732733225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3508771333974732732733225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (106179389982702146524969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3508771333974732732733225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G039082E2LogY ^ 2) * q11EdgeS003G039082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G039082E2LogY ^ 2) * q11EdgeS003G039082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G039082E2LogY ^ 2) * q11EdgeS003G039082E2LogH6)) = q11EdgeS003G039082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082E2LogY ^ 2) 5 0 q11EdgeS003G039082E2LogH6 q11EdgeS003G039082E2LogH5 q11EdgeS003G039082E2LogH6_exact hBridge32
theorem q11EdgeS003G039082E2LogH4_exact : hsum (q11EdgeS003G039082E2LogY ^ 2) 4 2 = q11EdgeS003G039082E2LogH4 := by
  have hBridge1 : q11EdgeS003G039082E2LogY = N3.frac (-325851791437) (1873171464115) := rfl
  have hInt2 : (1873171464115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1873171464115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3508771333974732732733225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-325851791437 : Int) * (-325851791437 : Int) * (3508771333974732732733225 : Int) = (106179389982702146524969 : Int) * 1873171464115 * 1873171464115 := rfl
  have hBridge6 : (q11EdgeS003G039082E2LogY * q11EdgeS003G039082E2LogY) = N3.frac (106179389982702146524969) (3508771333974732732733225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082E2LogY ^ 2) = (q11EdgeS003G039082E2LogY * q11EdgeS003G039082E2LogY) := pow_two q11EdgeS003G039082E2LogY
  have hBridge8 : (q11EdgeS003G039082E2LogY ^ 2) = N3.frac (106179389982702146524969) (3508771333974732732733225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082E2LogH4 = N3.frac (39552099183566379378790196) (347368362063498540540589275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3508771333974732732733225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38596484673722060060065475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (106179389982702146524969 : Int) * (1 : Int) * (38596484673722060060065475 : Int) = (106179389982702146524969 : Int) * 3508771333974732732733225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G039082E2LogY ^ 2) * q11EdgeS003G039082E2LogH5) = N3.frac (106179389982702146524969) (38596484673722060060065475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38596484673722060060065475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (347368362063498540540589275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38596484673722060060065475 + (106179389982702146524969 : Int) * 9) * (347368362063498540540589275 : Int) = (39552099183566379378790196 : Int) * 9 * 38596484673722060060065475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G039082E2LogY ^ 2) * q11EdgeS003G039082E2LogH5)) = N3.frac (39552099183566379378790196) (347368362063498540540589275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (347368362063498540540589275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (347368362063498540540589275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39552099183566379378790196 : Int) * 347368362063498540540589275 = (39552099183566379378790196 : Int) * 347368362063498540540589275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G039082E2LogY ^ 2) * q11EdgeS003G039082E2LogH5)) = q11EdgeS003G039082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082E2LogY ^ 2) 4 1 q11EdgeS003G039082E2LogH5 q11EdgeS003G039082E2LogH4 q11EdgeS003G039082E2LogH5_exact hBridge32
theorem q11EdgeS003G039082E2LogH3_exact : hsum (q11EdgeS003G039082E2LogY ^ 2) 3 3 = q11EdgeS003G039082E2LogH3 := by
  have hBridge1 : q11EdgeS003G039082E2LogY = N3.frac (-325851791437) (1873171464115) := rfl
  have hInt2 : (1873171464115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1873171464115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3508771333974732732733225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-325851791437 : Int) * (-325851791437 : Int) * (3508771333974732732733225 : Int) = (106179389982702146524969 : Int) * 1873171464115 * 1873171464115 := rfl
  have hBridge6 : (q11EdgeS003G039082E2LogY * q11EdgeS003G039082E2LogY) = N3.frac (106179389982702146524969) (3508771333974732732733225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082E2LogY ^ 2) = (q11EdgeS003G039082E2LogY * q11EdgeS003G039082E2LogY) := pow_two q11EdgeS003G039082E2LogY
  have hBridge8 : (q11EdgeS003G039082E2LogY ^ 2) = N3.frac (106179389982702146524969) (3508771333974732732733225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082E2LogH3 = N3.frac (178319067926440655135695044364384265580282279427049) (1218836151138159717555376228220403633298522871161875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082E2LogH4 = N3.frac (39552099183566379378790196) (347368362063498540540589275) := rfl
  have hInt19 : (3508771333974732732733225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (347368362063498540540589275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1218836151138159717555376228220403633298522871161875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (106179389982702146524969 : Int) * (39552099183566379378790196 : Int) * (1218836151138159717555376228220403633298522871161875 : Int) = (4199617763846409770641297475755175109064726403924 : Int) * 3508771333974732732733225 * 347368362063498540540589275 := rfl
  have hBridge23 : ((q11EdgeS003G039082E2LogY ^ 2) * q11EdgeS003G039082E2LogH4) = N3.frac (4199617763846409770641297475755175109064726403924) (1218836151138159717555376228220403633298522871161875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1218836151138159717555376228220403633298522871161875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1218836151138159717555376228220403633298522871161875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1218836151138159717555376228220403633298522871161875 + (4199617763846409770641297475755175109064726403924 : Int) * 7) * (1218836151138159717555376228220403633298522871161875 : Int) = (178319067926440655135695044364384265580282279427049 : Int) * 7 * 1218836151138159717555376228220403633298522871161875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G039082E2LogY ^ 2) * q11EdgeS003G039082E2LogH4)) = N3.frac (178319067926440655135695044364384265580282279427049) (1218836151138159717555376228220403633298522871161875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1218836151138159717555376228220403633298522871161875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1218836151138159717555376228220403633298522871161875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (178319067926440655135695044364384265580282279427049 : Int) * 1218836151138159717555376228220403633298522871161875 = (178319067926440655135695044364384265580282279427049 : Int) * 1218836151138159717555376228220403633298522871161875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G039082E2LogY ^ 2) * q11EdgeS003G039082E2LogH4)) = q11EdgeS003G039082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082E2LogY ^ 2) 3 2 q11EdgeS003G039082E2LogH4 q11EdgeS003G039082E2LogH3 q11EdgeS003G039082E2LogH4_exact hBridge32
theorem q11EdgeS003G039082E2LogH2_exact : hsum (q11EdgeS003G039082E2LogY ^ 2) 2 4 = q11EdgeS003G039082E2LogH2 := by
  have hBridge1 : q11EdgeS003G039082E2LogY = N3.frac (-325851791437) (1873171464115) := rfl
  have hInt2 : (1873171464115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1873171464115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3508771333974732732733225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-325851791437 : Int) * (-325851791437 : Int) * (3508771333974732732733225 : Int) = (106179389982702146524969 : Int) * 1873171464115 * 1873171464115 := rfl
  have hBridge6 : (q11EdgeS003G039082E2LogY * q11EdgeS003G039082E2LogY) = N3.frac (106179389982702146524969) (3508771333974732732733225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082E2LogY ^ 2) = (q11EdgeS003G039082E2LogY * q11EdgeS003G039082E2LogY) := pow_two q11EdgeS003G039082E2LogY
  have hBridge8 : (q11EdgeS003G039082E2LogY ^ 2) = N3.frac (106179389982702146524969) (3508771333974732732733225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082E2LogH2 = N3.frac (874257279439847422862037880109266333331418728004863152954565483735725645856) (4276617347925669631686625417472795265332571548142340226326782865200165796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082E2LogH3 = N3.frac (178319067926440655135695044364384265580282279427049) (1218836151138159717555376228220403633298522871161875) := rfl
  have hInt19 : (3508771333974732732733225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1218836151138159717555376228220403633298522871161875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4276617347925669631686625417472795265332571548142340226326782865200165796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (106179389982702146524969 : Int) * (178319067926440655135695044364384265580282279427049 : Int) * (4276617347925669631686625417472795265332571548142340226326782865200165796875 : Int) = (18933809854713496524712796614707280264904418376395107689208910695692486481 : Int) * 3508771333974732732733225 * 1218836151138159717555376228220403633298522871161875 := rfl
  have hBridge23 : ((q11EdgeS003G039082E2LogY ^ 2) * q11EdgeS003G039082E2LogH3) = N3.frac (18933809854713496524712796614707280264904418376395107689208910695692486481) (4276617347925669631686625417472795265332571548142340226326782865200165796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4276617347925669631686625417472795265332571548142340226326782865200165796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4276617347925669631686625417472795265332571548142340226326782865200165796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4276617347925669631686625417472795265332571548142340226326782865200165796875 + (18933809854713496524712796614707280264904418376395107689208910695692486481 : Int) * 5) * (4276617347925669631686625417472795265332571548142340226326782865200165796875 : Int) = (874257279439847422862037880109266333331418728004863152954565483735725645856 : Int) * 5 * 4276617347925669631686625417472795265332571548142340226326782865200165796875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G039082E2LogY ^ 2) * q11EdgeS003G039082E2LogH3)) = N3.frac (874257279439847422862037880109266333331418728004863152954565483735725645856) (4276617347925669631686625417472795265332571548142340226326782865200165796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4276617347925669631686625417472795265332571548142340226326782865200165796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4276617347925669631686625417472795265332571548142340226326782865200165796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (874257279439847422862037880109266333331418728004863152954565483735725645856 : Int) * 4276617347925669631686625417472795265332571548142340226326782865200165796875 = (874257279439847422862037880109266333331418728004863152954565483735725645856 : Int) * 4276617347925669631686625417472795265332571548142340226326782865200165796875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G039082E2LogY ^ 2) * q11EdgeS003G039082E2LogH3)) = q11EdgeS003G039082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082E2LogY ^ 2) 2 3 q11EdgeS003G039082E2LogH3 q11EdgeS003G039082E2LogH2 q11EdgeS003G039082E2LogH3_exact hBridge32
theorem q11EdgeS003G039082E2LogH1_exact : hsum (q11EdgeS003G039082E2LogY ^ 2) 1 5 = q11EdgeS003G039082E2LogH1 := by
  have hBridge1 : q11EdgeS003G039082E2LogY = N3.frac (-325851791437) (1873171464115) := rfl
  have hInt2 : (1873171464115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1873171464115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3508771333974732732733225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-325851791437 : Int) * (-325851791437 : Int) * (3508771333974732732733225 : Int) = (106179389982702146524969 : Int) * 1873171464115 * 1873171464115 := rfl
  have hBridge6 : (q11EdgeS003G039082E2LogY * q11EdgeS003G039082E2LogY) = N3.frac (106179389982702146524969) (3508771333974732732733225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082E2LogY ^ 2) = (q11EdgeS003G039082E2LogY * q11EdgeS003G039082E2LogY) := pow_two q11EdgeS003G039082E2LogY
  have hBridge8 : (q11EdgeS003G039082E2LogY ^ 2) = N3.frac (106179389982702146524969) (3508771333974732732733225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082E2LogH1 = N3.frac (5094718890212404944362868507592154704661988261067479993519585249756183483902618666715959823193269089) (15005672356780635532888604952293838611104379945674045451797875194597615854337901684752317378913671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082E2LogH2 = N3.frac (874257279439847422862037880109266333331418728004863152954565483735725645856) (4276617347925669631686625417472795265332571548142340226326782865200165796875) := rfl
  have hInt19 : (3508771333974732732733225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4276617347925669631686625417472795265332571548142340226326782865200165796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15005672356780635532888604952293838611104379945674045451797875194597615854337901684752317378913671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (106179389982702146524969 : Int) * (874257279439847422862037880109266333331418728004863152954565483735725645856 : Int) * (15005672356780635532888604952293838611104379945674045451797875194597615854337901684752317378913671875 : Int) = (92828104618859766733333523494208500960528279176131509586960184890311532456651438465187363555378464 : Int) * 3508771333974732732733225 * 4276617347925669631686625417472795265332571548142340226326782865200165796875 := rfl
  have hBridge23 : ((q11EdgeS003G039082E2LogY ^ 2) * q11EdgeS003G039082E2LogH2) = N3.frac (92828104618859766733333523494208500960528279176131509586960184890311532456651438465187363555378464) (15005672356780635532888604952293838611104379945674045451797875194597615854337901684752317378913671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15005672356780635532888604952293838611104379945674045451797875194597615854337901684752317378913671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15005672356780635532888604952293838611104379945674045451797875194597615854337901684752317378913671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15005672356780635532888604952293838611104379945674045451797875194597615854337901684752317378913671875 + (92828104618859766733333523494208500960528279176131509586960184890311532456651438465187363555378464 : Int) * 3) * (15005672356780635532888604952293838611104379945674045451797875194597615854337901684752317378913671875 : Int) = (5094718890212404944362868507592154704661988261067479993519585249756183483902618666715959823193269089 : Int) * 3 * 15005672356780635532888604952293838611104379945674045451797875194597615854337901684752317378913671875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G039082E2LogY ^ 2) * q11EdgeS003G039082E2LogH2)) = N3.frac (5094718890212404944362868507592154704661988261067479993519585249756183483902618666715959823193269089) (15005672356780635532888604952293838611104379945674045451797875194597615854337901684752317378913671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15005672356780635532888604952293838611104379945674045451797875194597615854337901684752317378913671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15005672356780635532888604952293838611104379945674045451797875194597615854337901684752317378913671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5094718890212404944362868507592154704661988261067479993519585249756183483902618666715959823193269089 : Int) * 15005672356780635532888604952293838611104379945674045451797875194597615854337901684752317378913671875 = (5094718890212404944362868507592154704661988261067479993519585249756183483902618666715959823193269089 : Int) * 15005672356780635532888604952293838611104379945674045451797875194597615854337901684752317378913671875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G039082E2LogY ^ 2) * q11EdgeS003G039082E2LogH2)) = q11EdgeS003G039082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082E2LogY ^ 2) 1 4 q11EdgeS003G039082E2LogH2 q11EdgeS003G039082E2LogH1 q11EdgeS003G039082E2LogH2_exact hBridge32
theorem q11EdgeS003G039082E2LogH0_exact : hsum (q11EdgeS003G039082E2LogY ^ 2) 0 6 = q11EdgeS003G039082E2LogH0 := by
  have hBridge1 : q11EdgeS003G039082E2LogY = N3.frac (-325851791437) (1873171464115) := rfl
  have hInt2 : (1873171464115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1873171464115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3508771333974732732733225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-325851791437 : Int) * (-325851791437 : Int) * (3508771333974732732733225 : Int) = (106179389982702146524969 : Int) * 1873171464115 * 1873171464115 := rfl
  have hBridge6 : (q11EdgeS003G039082E2LogY * q11EdgeS003G039082E2LogY) = N3.frac (106179389982702146524969) (3508771333974732732733225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082E2LogY ^ 2) = (q11EdgeS003G039082E2LogY * q11EdgeS003G039082E2LogY) := pow_two q11EdgeS003G039082E2LogY
  have hBridge8 : (q11EdgeS003G039082E2LogY ^ 2) = N3.frac (106179389982702146524969) (3508771333974732732733225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082E2LogH0 = N3.frac (53192427156385064576710984038585515100690277970118491106058454360726500540442797929687477226310443231982103303962001834930116) (52651473012488962150144917450439720756591934166435695660647300683505880156466795908775468269572927581650479864024289560546875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082E2LogH1 = N3.frac (5094718890212404944362868507592154704661988261067479993519585249756183483902618666715959823193269089) (15005672356780635532888604952293838611104379945674045451797875194597615854337901684752317378913671875) := rfl
  have hInt19 : (3508771333974732732733225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15005672356780635532888604952293838611104379945674045451797875194597615854337901684752317378913671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52651473012488962150144917450439720756591934166435695660647300683505880156466795908775468269572927581650479864024289560546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (106179389982702146524969 : Int) * (5094718890212404944362868507592154704661988261067479993519585249756183483902618666715959823193269089 : Int) * (52651473012488962150144917450439720756591934166435695660647300683505880156466795908775468269572927581650479864024289560546875 : Int) = (540954143896102426566066588145794344098343803682795445411153677220620383976002020912008956737515650331623439937712274383241 : Int) * 3508771333974732732733225 * 15005672356780635532888604952293838611104379945674045451797875194597615854337901684752317378913671875 := rfl
  have hBridge23 : ((q11EdgeS003G039082E2LogY ^ 2) * q11EdgeS003G039082E2LogH1) = N3.frac (540954143896102426566066588145794344098343803682795445411153677220620383976002020912008956737515650331623439937712274383241) (52651473012488962150144917450439720756591934166435695660647300683505880156466795908775468269572927581650479864024289560546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52651473012488962150144917450439720756591934166435695660647300683505880156466795908775468269572927581650479864024289560546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52651473012488962150144917450439720756591934166435695660647300683505880156466795908775468269572927581650479864024289560546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52651473012488962150144917450439720756591934166435695660647300683505880156466795908775468269572927581650479864024289560546875 + (540954143896102426566066588145794344098343803682795445411153677220620383976002020912008956737515650331623439937712274383241 : Int) * 1) * (52651473012488962150144917450439720756591934166435695660647300683505880156466795908775468269572927581650479864024289560546875 : Int) = (53192427156385064576710984038585515100690277970118491106058454360726500540442797929687477226310443231982103303962001834930116 : Int) * 1 * 52651473012488962150144917450439720756591934166435695660647300683505880156466795908775468269572927581650479864024289560546875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G039082E2LogY ^ 2) * q11EdgeS003G039082E2LogH1)) = N3.frac (53192427156385064576710984038585515100690277970118491106058454360726500540442797929687477226310443231982103303962001834930116) (52651473012488962150144917450439720756591934166435695660647300683505880156466795908775468269572927581650479864024289560546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52651473012488962150144917450439720756591934166435695660647300683505880156466795908775468269572927581650479864024289560546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52651473012488962150144917450439720756591934166435695660647300683505880156466795908775468269572927581650479864024289560546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53192427156385064576710984038585515100690277970118491106058454360726500540442797929687477226310443231982103303962001834930116 : Int) * 52651473012488962150144917450439720756591934166435695660647300683505880156466795908775468269572927581650479864024289560546875 = (53192427156385064576710984038585515100690277970118491106058454360726500540442797929687477226310443231982103303962001834930116 : Int) * 52651473012488962150144917450439720756591934166435695660647300683505880156466795908775468269572927581650479864024289560546875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G039082E2LogY ^ 2) * q11EdgeS003G039082E2LogH1)) = q11EdgeS003G039082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082E2LogY ^ 2) 0 5 q11EdgeS003G039082E2LogH1 q11EdgeS003G039082E2LogH0 q11EdgeS003G039082E2LogH1_exact hBridge32
theorem q11EdgeS003G039082E2LogP0_exact : (q11EdgeS003G039082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G039082E2LogP0 := by
  have hBridge1 : q11EdgeS003G039082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G039082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G039082E2LogP1_exact : (q11EdgeS003G039082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G039082E2LogP1 := by
  have hBridge1 : q11EdgeS003G039082E2LogP1 = N3.frac (106179389982702146524969) (3508771333974732732733225) := rfl
  have hBridge2 : q11EdgeS003G039082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G039082E2LogY = N3.frac (-325851791437) (1873171464115) := rfl
  have hInt4 : (1873171464115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1873171464115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3508771333974732732733225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-325851791437 : Int) * (-325851791437 : Int) * (3508771333974732732733225 : Int) = (106179389982702146524969 : Int) * 1873171464115 * 1873171464115 := rfl
  have hBridge8 : (q11EdgeS003G039082E2LogY * q11EdgeS003G039082E2LogY) = N3.frac (106179389982702146524969) (3508771333974732732733225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082E2LogY ^ 2) = (q11EdgeS003G039082E2LogY * q11EdgeS003G039082E2LogY) := pow_two q11EdgeS003G039082E2LogY
  have hBridge10 : (q11EdgeS003G039082E2LogY ^ 2) = N3.frac (106179389982702146524969) (3508771333974732732733225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3508771333974732732733225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3508771333974732732733225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (106179389982702146524969 : Int) * (3508771333974732732733225 : Int) = (106179389982702146524969 : Int) * 1 * 3508771333974732732733225 := rfl
  have hBridge15 : (q11EdgeS003G039082E2LogP0 * (q11EdgeS003G039082E2LogY ^ 2)) = N3.frac (106179389982702146524969) (3508771333974732732733225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3508771333974732732733225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3508771333974732732733225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (106179389982702146524969 : Int) * 3508771333974732732733225 = (106179389982702146524969 : Int) * 3508771333974732732733225 := rfl
  have hBridge19 : (q11EdgeS003G039082E2LogP0 * (q11EdgeS003G039082E2LogY ^ 2)) = q11EdgeS003G039082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082E2LogY ^ 2) 0 q11EdgeS003G039082E2LogP0 q11EdgeS003G039082E2LogP1 q11EdgeS003G039082E2LogP0_exact hBridge19
theorem q11EdgeS003G039082E2LogP2_exact : (q11EdgeS003G039082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G039082E2LogP2 := by
  have hBridge1 : q11EdgeS003G039082E2LogP2 = N3.frac (11274062857098748939722872112663642042540450961) (12311476274122825429852285133539430639379018900625) := rfl
  have hBridge2 : q11EdgeS003G039082E2LogP1 = N3.frac (106179389982702146524969) (3508771333974732732733225) := rfl
  have hBridge3 : q11EdgeS003G039082E2LogY = N3.frac (-325851791437) (1873171464115) := rfl
  have hInt4 : (1873171464115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1873171464115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3508771333974732732733225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-325851791437 : Int) * (-325851791437 : Int) * (3508771333974732732733225 : Int) = (106179389982702146524969 : Int) * 1873171464115 * 1873171464115 := rfl
  have hBridge8 : (q11EdgeS003G039082E2LogY * q11EdgeS003G039082E2LogY) = N3.frac (106179389982702146524969) (3508771333974732732733225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082E2LogY ^ 2) = (q11EdgeS003G039082E2LogY * q11EdgeS003G039082E2LogY) := pow_two q11EdgeS003G039082E2LogY
  have hBridge10 : (q11EdgeS003G039082E2LogY ^ 2) = N3.frac (106179389982702146524969) (3508771333974732732733225) := hBridge9.trans hBridge8
  have hInt11 : (3508771333974732732733225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3508771333974732732733225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12311476274122825429852285133539430639379018900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (106179389982702146524969 : Int) * (106179389982702146524969 : Int) * (12311476274122825429852285133539430639379018900625 : Int) = (11274062857098748939722872112663642042540450961 : Int) * 3508771333974732732733225 * 3508771333974732732733225 := rfl
  have hBridge15 : (q11EdgeS003G039082E2LogP1 * (q11EdgeS003G039082E2LogY ^ 2)) = N3.frac (11274062857098748939722872112663642042540450961) (12311476274122825429852285133539430639379018900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12311476274122825429852285133539430639379018900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12311476274122825429852285133539430639379018900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11274062857098748939722872112663642042540450961 : Int) * 12311476274122825429852285133539430639379018900625 = (11274062857098748939722872112663642042540450961 : Int) * 12311476274122825429852285133539430639379018900625 := rfl
  have hBridge19 : (q11EdgeS003G039082E2LogP1 * (q11EdgeS003G039082E2LogY ^ 2)) = q11EdgeS003G039082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082E2LogY ^ 2) 1 q11EdgeS003G039082E2LogP1 q11EdgeS003G039082E2LogP2 q11EdgeS003G039082E2LogP1_exact hBridge19
theorem q11EdgeS003G039082E2LogP3_exact : (q11EdgeS003G039082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G039082E2LogP3 := by
  have hBridge1 : q11EdgeS003G039082E2LogP3 = N3.frac (1197073116793385244812537811256928877127148352316686779612880306545209) (43198155029552218501885105226997931973056278264064042690169523890910765625) := rfl
  have hBridge2 : q11EdgeS003G039082E2LogP2 = N3.frac (11274062857098748939722872112663642042540450961) (12311476274122825429852285133539430639379018900625) := rfl
  have hBridge3 : q11EdgeS003G039082E2LogY = N3.frac (-325851791437) (1873171464115) := rfl
  have hInt4 : (1873171464115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1873171464115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3508771333974732732733225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-325851791437 : Int) * (-325851791437 : Int) * (3508771333974732732733225 : Int) = (106179389982702146524969 : Int) * 1873171464115 * 1873171464115 := rfl
  have hBridge8 : (q11EdgeS003G039082E2LogY * q11EdgeS003G039082E2LogY) = N3.frac (106179389982702146524969) (3508771333974732732733225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082E2LogY ^ 2) = (q11EdgeS003G039082E2LogY * q11EdgeS003G039082E2LogY) := pow_two q11EdgeS003G039082E2LogY
  have hBridge10 : (q11EdgeS003G039082E2LogY ^ 2) = N3.frac (106179389982702146524969) (3508771333974732732733225) := hBridge9.trans hBridge8
  have hInt11 : (12311476274122825429852285133539430639379018900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3508771333974732732733225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43198155029552218501885105226997931973056278264064042690169523890910765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11274062857098748939722872112663642042540450961 : Int) * (106179389982702146524969 : Int) * (43198155029552218501885105226997931973056278264064042690169523890910765625 : Int) = (1197073116793385244812537811256928877127148352316686779612880306545209 : Int) * 12311476274122825429852285133539430639379018900625 * 3508771333974732732733225 := rfl
  have hBridge15 : (q11EdgeS003G039082E2LogP2 * (q11EdgeS003G039082E2LogY ^ 2)) = N3.frac (1197073116793385244812537811256928877127148352316686779612880306545209) (43198155029552218501885105226997931973056278264064042690169523890910765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43198155029552218501885105226997931973056278264064042690169523890910765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43198155029552218501885105226997931973056278264064042690169523890910765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1197073116793385244812537811256928877127148352316686779612880306545209 : Int) * 43198155029552218501885105226997931973056278264064042690169523890910765625 = (1197073116793385244812537811256928877127148352316686779612880306545209 : Int) * 43198155029552218501885105226997931973056278264064042690169523890910765625 := rfl
  have hBridge19 : (q11EdgeS003G039082E2LogP2 * (q11EdgeS003G039082E2LogY ^ 2)) = q11EdgeS003G039082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082E2LogY ^ 2) 2 q11EdgeS003G039082E2LogP2 q11EdgeS003G039082E2LogP3 q11EdgeS003G039082E2LogP2_exact hBridge19
theorem q11EdgeS003G039082E2LogP4_exact : (q11EdgeS003G039082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G039082E2LogP4 := by
  have hBridge1 : q11EdgeS003G039082E2LogP4 = N3.frac (127104493305813605956005280070580963602136814521300233142207400781848260987009891965245823521) (151572448048289247806955605578725642536407878239131772240382577723208240952908097825780983625390625) := rfl
  have hBridge2 : q11EdgeS003G039082E2LogP3 = N3.frac (1197073116793385244812537811256928877127148352316686779612880306545209) (43198155029552218501885105226997931973056278264064042690169523890910765625) := rfl
  have hBridge3 : q11EdgeS003G039082E2LogY = N3.frac (-325851791437) (1873171464115) := rfl
  have hInt4 : (1873171464115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1873171464115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3508771333974732732733225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-325851791437 : Int) * (-325851791437 : Int) * (3508771333974732732733225 : Int) = (106179389982702146524969 : Int) * 1873171464115 * 1873171464115 := rfl
  have hBridge8 : (q11EdgeS003G039082E2LogY * q11EdgeS003G039082E2LogY) = N3.frac (106179389982702146524969) (3508771333974732732733225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082E2LogY ^ 2) = (q11EdgeS003G039082E2LogY * q11EdgeS003G039082E2LogY) := pow_two q11EdgeS003G039082E2LogY
  have hBridge10 : (q11EdgeS003G039082E2LogY ^ 2) = N3.frac (106179389982702146524969) (3508771333974732732733225) := hBridge9.trans hBridge8
  have hInt11 : (43198155029552218501885105226997931973056278264064042690169523890910765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3508771333974732732733225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (151572448048289247806955605578725642536407878239131772240382577723208240952908097825780983625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1197073116793385244812537811256928877127148352316686779612880306545209 : Int) * (106179389982702146524969 : Int) * (151572448048289247806955605578725642536407878239131772240382577723208240952908097825780983625390625 : Int) = (127104493305813605956005280070580963602136814521300233142207400781848260987009891965245823521 : Int) * 43198155029552218501885105226997931973056278264064042690169523890910765625 * 3508771333974732732733225 := rfl
  have hBridge15 : (q11EdgeS003G039082E2LogP3 * (q11EdgeS003G039082E2LogY ^ 2)) = N3.frac (127104493305813605956005280070580963602136814521300233142207400781848260987009891965245823521) (151572448048289247806955605578725642536407878239131772240382577723208240952908097825780983625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (151572448048289247806955605578725642536407878239131772240382577723208240952908097825780983625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (151572448048289247806955605578725642536407878239131772240382577723208240952908097825780983625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (127104493305813605956005280070580963602136814521300233142207400781848260987009891965245823521 : Int) * 151572448048289247806955605578725642536407878239131772240382577723208240952908097825780983625390625 = (127104493305813605956005280070580963602136814521300233142207400781848260987009891965245823521 : Int) * 151572448048289247806955605578725642536407878239131772240382577723208240952908097825780983625390625 := rfl
  have hBridge19 : (q11EdgeS003G039082E2LogP3 * (q11EdgeS003G039082E2LogY ^ 2)) = q11EdgeS003G039082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082E2LogY ^ 2) 3 q11EdgeS003G039082E2LogP3 q11EdgeS003G039082E2LogP4 q11EdgeS003G039082E2LogP3_exact hBridge19
theorem q11EdgeS003G039082E2LogP5_exact : (q11EdgeS003G039082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G039082E2LogP5 := by
  have hBridge1 : q11EdgeS003G039082E2LogP5 = N3.frac (13495877563271737232886985113892596808115206332218541937532995127874768660149088165174609455826432835727110793995849) (531833060732211738890352701519593138955474082489249451117649501853594749055220160694701699692655834158085655192164541015625) := rfl
  have hBridge2 : q11EdgeS003G039082E2LogP4 = N3.frac (127104493305813605956005280070580963602136814521300233142207400781848260987009891965245823521) (151572448048289247806955605578725642536407878239131772240382577723208240952908097825780983625390625) := rfl
  have hBridge3 : q11EdgeS003G039082E2LogY = N3.frac (-325851791437) (1873171464115) := rfl
  have hInt4 : (1873171464115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1873171464115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3508771333974732732733225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-325851791437 : Int) * (-325851791437 : Int) * (3508771333974732732733225 : Int) = (106179389982702146524969 : Int) * 1873171464115 * 1873171464115 := rfl
  have hBridge8 : (q11EdgeS003G039082E2LogY * q11EdgeS003G039082E2LogY) = N3.frac (106179389982702146524969) (3508771333974732732733225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082E2LogY ^ 2) = (q11EdgeS003G039082E2LogY * q11EdgeS003G039082E2LogY) := pow_two q11EdgeS003G039082E2LogY
  have hBridge10 : (q11EdgeS003G039082E2LogY ^ 2) = N3.frac (106179389982702146524969) (3508771333974732732733225) := hBridge9.trans hBridge8
  have hInt11 : (151572448048289247806955605578725642536407878239131772240382577723208240952908097825780983625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3508771333974732732733225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (531833060732211738890352701519593138955474082489249451117649501853594749055220160694701699692655834158085655192164541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (127104493305813605956005280070580963602136814521300233142207400781848260987009891965245823521 : Int) * (106179389982702146524969 : Int) * (531833060732211738890352701519593138955474082489249451117649501853594749055220160694701699692655834158085655192164541015625 : Int) = (13495877563271737232886985113892596808115206332218541937532995127874768660149088165174609455826432835727110793995849 : Int) * 151572448048289247806955605578725642536407878239131772240382577723208240952908097825780983625390625 * 3508771333974732732733225 := rfl
  have hBridge15 : (q11EdgeS003G039082E2LogP4 * (q11EdgeS003G039082E2LogY ^ 2)) = N3.frac (13495877563271737232886985113892596808115206332218541937532995127874768660149088165174609455826432835727110793995849) (531833060732211738890352701519593138955474082489249451117649501853594749055220160694701699692655834158085655192164541015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (531833060732211738890352701519593138955474082489249451117649501853594749055220160694701699692655834158085655192164541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (531833060732211738890352701519593138955474082489249451117649501853594749055220160694701699692655834158085655192164541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13495877563271737232886985113892596808115206332218541937532995127874768660149088165174609455826432835727110793995849 : Int) * 531833060732211738890352701519593138955474082489249451117649501853594749055220160694701699692655834158085655192164541015625 = (13495877563271737232886985113892596808115206332218541937532995127874768660149088165174609455826432835727110793995849 : Int) * 531833060732211738890352701519593138955474082489249451117649501853594749055220160694701699692655834158085655192164541015625 := rfl
  have hBridge19 : (q11EdgeS003G039082E2LogP4 * (q11EdgeS003G039082E2LogY ^ 2)) = q11EdgeS003G039082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082E2LogY ^ 2) 4 q11EdgeS003G039082E2LogP4 q11EdgeS003G039082E2LogP5 q11EdgeS003G039082E2LogP4_exact hBridge19
theorem q11EdgeS003G039082E2LogP6_exact : (q11EdgeS003G039082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G039082E2LogP6 := by
  have hBridge1 : q11EdgeS003G039082E2LogP6 = N3.frac (1432984046949429751021795093864554011012779835066541929061511446040827805225817331152714158943370970483119297451427982334571353805160853681) (1866080597957227631749934753957494033234105455496984312858160344696210499640217363613273864839405109520931772418586872310758587664086056523681640625) := rfl
  have hBridge2 : q11EdgeS003G039082E2LogP5 = N3.frac (13495877563271737232886985113892596808115206332218541937532995127874768660149088165174609455826432835727110793995849) (531833060732211738890352701519593138955474082489249451117649501853594749055220160694701699692655834158085655192164541015625) := rfl
  have hBridge3 : q11EdgeS003G039082E2LogY = N3.frac (-325851791437) (1873171464115) := rfl
  have hInt4 : (1873171464115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1873171464115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3508771333974732732733225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-325851791437 : Int) * (-325851791437 : Int) * (3508771333974732732733225 : Int) = (106179389982702146524969 : Int) * 1873171464115 * 1873171464115 := rfl
  have hBridge8 : (q11EdgeS003G039082E2LogY * q11EdgeS003G039082E2LogY) = N3.frac (106179389982702146524969) (3508771333974732732733225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082E2LogY ^ 2) = (q11EdgeS003G039082E2LogY * q11EdgeS003G039082E2LogY) := pow_two q11EdgeS003G039082E2LogY
  have hBridge10 : (q11EdgeS003G039082E2LogY ^ 2) = N3.frac (106179389982702146524969) (3508771333974732732733225) := hBridge9.trans hBridge8
  have hInt11 : (531833060732211738890352701519593138955474082489249451117649501853594749055220160694701699692655834158085655192164541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3508771333974732732733225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1866080597957227631749934753957494033234105455496984312858160344696210499640217363613273864839405109520931772418586872310758587664086056523681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13495877563271737232886985113892596808115206332218541937532995127874768660149088165174609455826432835727110793995849 : Int) * (106179389982702146524969 : Int) * (1866080597957227631749934753957494033234105455496984312858160344696210499640217363613273864839405109520931772418586872310758587664086056523681640625 : Int) = (1432984046949429751021795093864554011012779835066541929061511446040827805225817331152714158943370970483119297451427982334571353805160853681 : Int) * 531833060732211738890352701519593138955474082489249451117649501853594749055220160694701699692655834158085655192164541015625 * 3508771333974732732733225 := rfl
  have hBridge15 : (q11EdgeS003G039082E2LogP5 * (q11EdgeS003G039082E2LogY ^ 2)) = N3.frac (1432984046949429751021795093864554011012779835066541929061511446040827805225817331152714158943370970483119297451427982334571353805160853681) (1866080597957227631749934753957494033234105455496984312858160344696210499640217363613273864839405109520931772418586872310758587664086056523681640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1866080597957227631749934753957494033234105455496984312858160344696210499640217363613273864839405109520931772418586872310758587664086056523681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1866080597957227631749934753957494033234105455496984312858160344696210499640217363613273864839405109520931772418586872310758587664086056523681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1432984046949429751021795093864554011012779835066541929061511446040827805225817331152714158943370970483119297451427982334571353805160853681 : Int) * 1866080597957227631749934753957494033234105455496984312858160344696210499640217363613273864839405109520931772418586872310758587664086056523681640625 = (1432984046949429751021795093864554011012779835066541929061511446040827805225817331152714158943370970483119297451427982334571353805160853681 : Int) * 1866080597957227631749934753957494033234105455496984312858160344696210499640217363613273864839405109520931772418586872310758587664086056523681640625 := rfl
  have hBridge19 : (q11EdgeS003G039082E2LogP5 * (q11EdgeS003G039082E2LogY ^ 2)) = q11EdgeS003G039082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082E2LogY ^ 2) 5 q11EdgeS003G039082E2LogP5 q11EdgeS003G039082E2LogP6 q11EdgeS003G039082E2LogP5_exact hBridge19
def q11EdgeS003G039082E2LogPositive : QI := ⟨((-1148589733593 : Rat) / 1099511627776), ((-1148589732985 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G039082E2LogPositive_exact : logPos q11EdgeS003G039082E2LogArgument q11EdgeS003G039082E2LogK = q11EdgeS003G039082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G039082E2LogArgument q11EdgeS003G039082E2LogK q11EdgeS003G039082E2LogDown q11EdgeS003G039082E2LogUp q11EdgeS003G039082E2LogY q11EdgeS003G039082E2LogH0 q11EdgeS003G039082E2LogP6 q11EdgeS003G039082E2LogPositive
    q11EdgeS003G039082E2LogDown_exact q11EdgeS003G039082E2LogUp_exact q11EdgeS003G039082E2LogY_exact q11EdgeS003G039082E2LogH0_exact q11EdgeS003G039082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082E2LogDown = N3.frac (773659836339) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G039082E2LogUp = N3.frac (193414959085) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G039082E2LogY = N3.frac (-325851791437) (1873171464115) := rfl
  have hBridge7 : q11EdgeS003G039082E2LogH0 = N3.frac (53192427156385064576710984038585515100690277970118491106058454360726500540442797929687477226310443231982103303962001834930116) (52651473012488962150144917450439720756591934166435695660647300683505880156466795908775468269572927581650479864024289560546875) := rfl
  have hBridge8 : q11EdgeS003G039082E2LogP6 = N3.frac (1432984046949429751021795093864554011012779835066541929061511446040827805225817331152714158943370970483119297451427982334571353805160853681) (1866080597957227631749934753957494033234105455496984312858160344696210499640217363613273864839405109520931772418586872310758587664086056523681640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (773659836339 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 773659836338 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G039082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1873171464115 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1873171464114 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-325851791437 : Int) * 1 < (0 : Int) * 1873171464115 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 325851791436 rfl
  have hBridge16 : q11EdgeS003G039082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G039082E2LogY) = N3.frac (325851791437) (1873171464115) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-325851791437) (1873171464115))
  have hInt18 : (1873171464115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (52651473012488962150144917450439720756591934166435695660647300683505880156466795908775468269572927581650479864024289560546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98625236790615358911063773480065984680177068860142044131653256409945349763900633377823835875310646263887095575086704592052299783837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-325851791437 : Int) * (53192427156385064576710984038585515100690277970118491106058454360726500540442797929687477226310443231982103303962001834930116 : Int) * (98625236790615358911063773480065984680177068860142044131653256409945349763900633377823835875310646263887095575086704592052299783837890625 : Int) = (-17332847679790201045312204258368203227079342511852606282068498917482034817903234374613259219738397797042860533919214837688659460302216692 : Int) * 1873171464115 * 52651473012488962150144917450439720756591934166435695660647300683505880156466795908775468269572927581650479864024289560546875 := rfl
  have hBridge22 : (q11EdgeS003G039082E2LogY * q11EdgeS003G039082E2LogH0) = N3.frac (-17332847679790201045312204258368203227079342511852606282068498917482034817903234374613259219738397797042860533919214837688659460302216692) (98625236790615358911063773480065984680177068860142044131653256409945349763900633377823835875310646263887095575086704592052299783837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98625236790615358911063773480065984680177068860142044131653256409945349763900633377823835875310646263887095575086704592052299783837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (98625236790615358911063773480065984680177068860142044131653256409945349763900633377823835875310646263887095575086704592052299783837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-17332847679790201045312204258368203227079342511852606282068498917482034817903234374613259219738397797042860533919214837688659460302216692 : Int) * (98625236790615358911063773480065984680177068860142044131653256409945349763900633377823835875310646263887095575086704592052299783837890625 : Int) = (-34665695359580402090624408516736406454158685023705212564136997834964069635806468749226518439476795594085721067838429675377318920604433384 : Int) * 1 * 98625236790615358911063773480065984680177068860142044131653256409945349763900633377823835875310646263887095575086704592052299783837890625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G039082E2LogY * q11EdgeS003G039082E2LogH0)) = N3.frac (-34665695359580402090624408516736406454158685023705212564136997834964069635806468749226518439476795594085721067838429675377318920604433384) (98625236790615358911063773480065984680177068860142044131653256409945349763900633377823835875310646263887095575086704592052299783837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1873171464115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1866080597957227631749934753957494033234105455496984312858160344696210499640217363613273864839405109520931772418586872310758587664086056523681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3495488925832134761111359342626281388709505784625595080283707433200033696503301639736321532049693088346935694380346346245662216921045656301821385939676513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (325851791437 : Int) * (1432984046949429751021795093864554011012779835066541929061511446040827805225817331152714158943370970483119297451427982334571353805160853681 : Int) * (3495488925832134761111359342626281388709505784625595080283707433200033696503301639736321532049693088346935694380346346245662216921045656301821385939676513671875 : Int) = (466940418799113799316036812567302491923558135957702079685367276859284101375273487678634176916492185767585672442332676537510465134914010827898085729597 : Int) * 1873171464115 * 1866080597957227631749934753957494033234105455496984312858160344696210499640217363613273864839405109520931772418586872310758587664086056523681640625 := rfl
  have hBridge32 : ((-q11EdgeS003G039082E2LogY) * q11EdgeS003G039082E2LogP6) = N3.frac (466940418799113799316036812567302491923558135957702079685367276859284101375273487678634176916492185767585672442332676537510465134914010827898085729597) (3495488925832134761111359342626281388709505784625595080283707433200033696503301639736321532049693088346935694380346346245662216921045656301821385939676513671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1873171464115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1873171464115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3508771333974732732733225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-325851791437 : Int) * (-325851791437 : Int) * (3508771333974732732733225 : Int) = (106179389982702146524969 : Int) * 1873171464115 * 1873171464115 := rfl
  have hBridge37 : (q11EdgeS003G039082E2LogY * q11EdgeS003G039082E2LogY) = N3.frac (106179389982702146524969) (3508771333974732732733225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G039082E2LogY ^ 2) = (q11EdgeS003G039082E2LogY * q11EdgeS003G039082E2LogY) := pow_two q11EdgeS003G039082E2LogY
  have hBridge39 : (q11EdgeS003G039082E2LogY ^ 2) = N3.frac (106179389982702146524969) (3508771333974732732733225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3508771333974732732733225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3508771333974732732733225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3508771333974732732733225 - (106179389982702146524969 : Int) * 1) * (3508771333974732732733225 : Int) = (3402591943992030586208256 : Int) * 1 * 3508771333974732732733225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G039082E2LogY ^ 2)) = N3.frac (3402591943992030586208256) (3508771333974732732733225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3495488925832134761111359342626281388709505784625595080283707433200033696503301639736321532049693088346935694380346346245662216921045656301821385939676513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3508771333974732732733225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3389711476546002522334960205218776766215308501289729445540988093594876109341547166718658025845363507197066741158710026069309076893487261691626808934400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3402591943992030586208256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (466940418799113799316036812567302491923558135957702079685367276859284101375273487678634176916492185767585672442332676537510465134914010827898085729597 : Int) * 3508771333974732732733225 * (3389711476546002522334960205218776766215308501289729445540988093594876109341547166718658025845363507197066741158710026069309076893487261691626808934400000000000 : Int) = (466940418799113799316036812567302491923558135957702079685367276859284101375273487678634176916492185767585672442332676537510465134914010827898085729597 : Int) * 3495488925832134761111359342626281388709505784625595080283707433200033696503301639736321532049693088346935694380346346245662216921045656301821385939676513671875 * (3402591943992030586208256 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G039082E2LogY) * q11EdgeS003G039082E2LogP6) / ((1 : Rat) - (q11EdgeS003G039082E2LogY ^ 2))) = N3.frac (466940418799113799316036812567302491923558135957702079685367276859284101375273487678634176916492185767585672442332676537510465134914010827898085729597) (3389711476546002522334960205218776766215308501289729445540988093594876109341547166718658025845363507197066741158710026069309076893487261691626808934400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3389711476546002522334960205218776766215308501289729445540988093594876109341547166718658025845363507197066741158710026069309076893487261691626808934400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1694855738273001261167480102609388383107654250644864722770494046797438054670773583359329012922681753598533370579355013034654538446743630845813404467200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (466940418799113799316036812567302491923558135957702079685367276859284101375273487678634176916492185767585672442332676537510465134914010827898085729597 : Int) * (1694855738273001261167480102609388383107654250644864722770494046797438054670773583359329012922681753598533370579355013034654538446743630845813404467200000000000 : Int) = (466940418799113799316036812567302491923558135957702079685367276859284101375273487678634176916492185767585672442332676537510465134914010827898085729597 : Int) * 1 * 3389711476546002522334960205218776766215308501289729445540988093594876109341547166718658025845363507197066741158710026069309076893487261691626808934400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G039082E2LogY) * q11EdgeS003G039082E2LogP6) / ((1 : Rat) - (q11EdgeS003G039082E2LogY ^ 2)))) = N3.frac (466940418799113799316036812567302491923558135957702079685367276859284101375273487678634176916492185767585672442332676537510465134914010827898085729597) (1694855738273001261167480102609388383107654250644864722770494046797438054670773583359329012922681753598533370579355013034654538446743630845813404467200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge61 : (q11EdgeS003G039082E2LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS003G039082E2LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge62 : (q11EdgeS003G039082E2LogK : Rat) = N3.frac (-1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-1 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hBridge66 : (q11EdgeS003G039082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((193414959085 : Int) * 1099511627776 - (773659836339 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G039082E2LogUp - q11EdgeS003G039082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (773659836339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (773659836339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (773659836339 : Int) = (1 : Int) * 1099511627776 * (773659836339 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G039082E2LogUp - q11EdgeS003G039082E2LogDown) / q11EdgeS003G039082E2LogDown) = N3.frac (1) (773659836339) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (98625236790615358911063773480065984680177068860142044131653256409945349763900633377823835875310646263887095575086704592052299783837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1694855738273001261167480102609388383107654250644864722770494046797438054670773583359329012922681753598533370579355013034654538446743630845813404467200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (11186047872601808323705368677221963328510518054256107170285260708863091160827105650171571485289699573750320245823743086028719953748507963582368469483520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-34665695359580402090624408516736406454158685023705212564136997834964069635806468749226518439476795594085721067838429675377318920604433384 : Int) * 1694855738273001261167480102609388383107654250644864722770494046797438054670773583359329012922681753598533370579355013034654538446743630845813404467200000000000 - (466940418799113799316036812567302491923558135957702079685367276859284101375273487678634176916492185767585672442332676537510465134914010827898085729597 : Int) * 98625236790615358911063773480065984680177068860142044131653256409945349763900633377823835875310646263887095575086704592052299783837890625) * (11186047872601808323705368677221963328510518054256107170285260708863091160827105650171571485289699573750320245823743086028719953748507963582368469483520000000000 : Int) = (-3931773861861479900845495552521523314952197294277110356701096945957068304989377961885858824881154231448410487649637197706501995650176176319436056972690029242617 : Int) * 98625236790615358911063773480065984680177068860142044131653256409945349763900633377823835875310646263887095575086704592052299783837890625 * 1694855738273001261167480102609388383107654250644864722770494046797438054670773583359329012922681753598533370579355013034654538446743630845813404467200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G039082E2LogY * q11EdgeS003G039082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082E2LogY) * q11EdgeS003G039082E2LogP6) / ((1 : Rat) - (q11EdgeS003G039082E2LogY ^ 2))))) = N3.frac (-3931773861861479900845495552521523314952197294277110356701096945957068304989377961885858824881154231448410487649637197706501995650176176319436056972690029242617) (11186047872601808323705368677221963328510518054256107170285260708863091160827105650171571485289699573750320245823743086028719953748507963582368469483520000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G039082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (11186047872601808323705368677221963328510518054256107170285260708863091160827105650171571485289699573750320245823743086028719953748507963582368469483520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (546193743779385172055926204942478678149927639367973982924084995549955623087261018074783763930161111999527355753112455372496091491626365409295335424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3931773861861479900845495552521523314952197294277110356701096945957068304989377961885858824881154231448410487649637197706501995650176176319436056972690029242617 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 11186047872601808323705368677221963328510518054256107170285260708863091160827105650171571485289699573750320245823743086028719953748507963582368469483520000000000) * (546193743779385172055926204942478678149927639367973982924084995549955623087261018074783763930161111999527355753112455372496091491626365409295335424000000000000000000000 : Int) = (-570573799138867072290575156666102929609740923270121545533203927888274886335388393843438700691641486042895197916560413845516224374901107803724433590823943461447934426357 : Int) * 11186047872601808323705368677221963328510518054256107170285260708863091160827105650171571485289699573750320245823743086028719953748507963582368469483520000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G039082E2LogY * q11EdgeS003G039082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082E2LogY) * q11EdgeS003G039082E2LogP6) / ((1 : Rat) - (q11EdgeS003G039082E2LogY ^ 2))))) + ((q11EdgeS003G039082E2LogK : Rat) * L2.hi)) = N3.frac (-570573799138867072290575156666102929609740923270121545533203927888274886335388393843438700691641486042895197916560413845516224374901107803724433590823943461447934426357) (546193743779385172055926204942478678149927639367973982924084995549955623087261018074783763930161111999527355753112455372496091491626365409295335424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (98625236790615358911063773480065984680177068860142044131653256409945349763900633377823835875310646263887095575086704592052299783837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1694855738273001261167480102609388383107654250644864722770494046797438054670773583359329012922681753598533370579355013034654538446743630845813404467200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (55930239363009041618526843386109816642552590271280535851426303544315455804135528250857857426448497868751601229118715430143599768742539817911842347417600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-34665695359580402090624408516736406454158685023705212564136997834964069635806468749226518439476795594085721067838429675377318920604433384 : Int) * 1694855738273001261167480102609388383107654250644864722770494046797438054670773583359329012922681753598533370579355013034654538446743630845813404467200000000000 + (466940418799113799316036812567302491923558135957702079685367276859284101375273487678634176916492185767585672442332676537510465134914010827898085729597 : Int) * 98625236790615358911063773480065984680177068860142044131653256409945349763900633377823835875310646263887095575086704592052299783837890625) * (55930239363009041618526843386109816642552590271280535851426303544315455804135528250857857426448497868751601229118715430143599768742539817911842347417600000000000 : Int) = (-19658869278489331863485967007749186945319022004430714810297147470551101252234139118661243937615915480753568177587531607338553326775190182692855570222176488059683 : Int) * 98625236790615358911063773480065984680177068860142044131653256409945349763900633377823835875310646263887095575086704592052299783837890625 * 1694855738273001261167480102609388383107654250644864722770494046797438054670773583359329012922681753598533370579355013034654538446743630845813404467200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G039082E2LogY * q11EdgeS003G039082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082E2LogY) * q11EdgeS003G039082E2LogP6) / ((1 : Rat) - (q11EdgeS003G039082E2LogY ^ 2))))) = N3.frac (-19658869278489331863485967007749186945319022004430714810297147470551101252234139118661243937615915480753568177587531607338553326775190182692855570222176488059683) (55930239363009041618526843386109816642552590271280535851426303544315455804135528250857857426448497868751601229118715430143599768742539817911842347417600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (55930239363009041618526843386109816642552590271280535851426303544315455804135528250857857426448497868751601229118715430143599768742539817911842347417600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (773659836339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (55930239363009041618526843386109816642552590271280535851426303544315455804135528250857857426448497868751601229118715430143599768742539817911842347417600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-19658869278489331863485967007749186945319022004430714810297147470551101252234139118661243937615915480753568177587531607338553326775190182692855570222176488059683 : Int) * 773659836339 + (1 : Int) * 55930239363009041618526843386109816642552590271280535851426303544315455804135528250857857426448497868751601229118715430143599768742539817911842347417600000000000) * (55930239363009041618526843386109816642552590271280535851426303544315455804135528250857857426448497868751601229118715430143599768742539817911842347417600000000000 : Int) = (-19658869278417038800390338384177846814389147143694988298468931990664587851966599040345171909157003158751011461292018918471323680509628130580954282183776488059683 : Int) * 55930239363009041618526843386109816642552590271280535851426303544315455804135528250857857426448497868751601229118715430143599768742539817911842347417600000000000 * 773659836339 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G039082E2LogY * q11EdgeS003G039082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082E2LogY) * q11EdgeS003G039082E2LogP6) / ((1 : Rat) - (q11EdgeS003G039082E2LogY ^ 2))))) + ((q11EdgeS003G039082E2LogUp - q11EdgeS003G039082E2LogDown) / q11EdgeS003G039082E2LogDown)) = N3.frac (-19658869278417038800390338384177846814389147143694988298468931990664587851966599040345171909157003158751011461292018918471323680509628130580954282183776488059683) (55930239363009041618526843386109816642552590271280535851426303544315455804135528250857857426448497868751601229118715430143599768742539817911842347417600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G039082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (55930239363009041618526843386109816642552590271280535851426303544315455804135528250857857426448497868751601229118715430143599768742539817911842347417600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (546193743779385172055926204942478678149927639367973982924084995549955623087261018074783763930161111999527355753112455372496091491626365409295335424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-19658869278417038800390338384177846814389147143694988298468931990664587851966599040345171909157003158751011461292018918471323680509628130580954282183776488059683 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 55930239363009041618526843386109816642552590271280535851426303544315455804135528250857857426448497868751601229118715430143599768742539817911842347417600000000000) * (546193743779385172055926204942478678149927639367973982924084995549955623087261018074783763930161111999527355753112455372496091491626365409295335424000000000000000000000 : Int) = (-570573798837203393541619398679845324121553753630700907821493914905930802264766156806051614060265475039556342112042683689950424580268573951709105441913629028134322684683 : Int) * 55930239363009041618526843386109816642552590271280535851426303544315455804135528250857857426448497868751601229118715430143599768742539817911842347417600000000000 * 1000000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G039082E2LogY * q11EdgeS003G039082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082E2LogY) * q11EdgeS003G039082E2LogP6) / ((1 : Rat) - (q11EdgeS003G039082E2LogY ^ 2))))) + ((q11EdgeS003G039082E2LogUp - q11EdgeS003G039082E2LogDown) / q11EdgeS003G039082E2LogDown)) + ((q11EdgeS003G039082E2LogK : Rat) * L2.lo)) = N3.frac (-570573798837203393541619398679845324121553753630700907821493914905930802264766156806051614060265475039556342112042683689950424580268573951709105441913629028134322684683) (546193743779385172055926204942478678149927639367973982924084995549955623087261018074783763930161111999527355753112455372496091491626365409295335424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (546193743779385172055926204942478678149927639367973982924084995549955623087261018074783763930161111999527355753112455372496091491626365409295335424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1148589733593 : Int) * 546193743779385172055926204942478678149927639367973982924084995549955623087261018074783763930161111999527355753112455372496091491626365409295335424000000000000000000000 ≤ (-570573799138867072290575156666102929609740923270121545533203927888274886335388393843438700691641486042895197916560413845516224374901107803724433590823943461447934426357 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 215114014352992462536055367739586443516158468347963573018077105605180554592378468884366932670477065372146542537635644335715915458691427719288886099989717003306132307968 rfl
  have hInt115 : (-570573799138867072290575156666102929609740923270121545533203927888274886335388393843438700691641486042895197916560413845516224374901107803724433590823943461447934426357 : Int) * 1099511627776 < ((-1148589733593 : Int)+1) * 546193743779385172055926204942478678149927639367973982924084995549955623087261018074783763930161111999527355753112455372496091491626365409295335424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 331079729426392709519870837202892234633769171020010409906007889944775068494882549190416831259684046627380813215476811036780176032934937690006449324010282996693867692031 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G039082E2LogY * q11EdgeS003G039082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082E2LogY) * q11EdgeS003G039082E2LogP6) / ((1 : Rat) - (q11EdgeS003G039082E2LogY ^ 2))))) + ((q11EdgeS003G039082E2LogK : Rat) * L2.hi))) = N3.frac (-1148589733593) 1099511627776 := root129_rdn_cert (-1148589733593 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (546193743779385172055926204942478678149927639367973982924084995549955623087261018074783763930161111999527355753112455372496091491626365409295335424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1148589732985 : Int)-1) * 546193743779385172055926204942478678149927639367973982924084995549955623087261018074783763930161111999527355753112455372496091491626365409295335424000000000000000000000 < (-570573798837203393541619398679845324121553753630700907821493914905930802264766156806051614060265475039556342112042683689950424580268573951709105441913629028134322684683 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 358234002426877748266860616431734836107713719958004128793721031395765326784931889357188560061474398193677138397249471702332183438284575388193026940625964588952287444991 rfl
  have hInt119 : (-570573798837203393541619398679845324121553753630700907821493914905930802264766156806051614060265475039556342112042683689950424580268573951709105441913629028134322684683 : Int) * 1099511627776 ≤ (-1148589732985 : Int) * 546193743779385172055926204942478678149927639367973982924084995549955623087261018074783763930161111999527355753112455372496091491626365409295335424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187959741352507423789065588510743842042213919409969854130363964154190296302329128717595203868686713805850217355862983670163908053341790021102308483374035411047712555008 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G039082E2LogY * q11EdgeS003G039082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082E2LogY) * q11EdgeS003G039082E2LogP6) / ((1 : Rat) - (q11EdgeS003G039082E2LogY ^ 2))))) + ((q11EdgeS003G039082E2LogUp - q11EdgeS003G039082E2LogDown) / q11EdgeS003G039082E2LogDown)) + ((q11EdgeS003G039082E2LogK : Rat) * L2.lo))) = N3.frac (-1148589732985) 1099511627776 := root129_rup_cert (-1148589732985 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G039082E2LogPositive.lo = N3.frac (-1148589733593) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G039082E2LogPositive.hi = N3.frac (-1148589732985) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1148589733593 : Int) * 1099511627776 = (-1148589733593 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G039082E2LogY * q11EdgeS003G039082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082E2LogY) * q11EdgeS003G039082E2LogP6) / ((1 : Rat) - (q11EdgeS003G039082E2LogY ^ 2))))) + ((q11EdgeS003G039082E2LogK : Rat) * L2.hi))) = q11EdgeS003G039082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1148589732985 : Int) * 1099511627776 = (-1148589732985 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G039082E2LogY * q11EdgeS003G039082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082E2LogY) * q11EdgeS003G039082E2LogP6) / ((1 : Rat) - (q11EdgeS003G039082E2LogY ^ 2))))) + ((q11EdgeS003G039082E2LogUp - q11EdgeS003G039082E2LogDown) / q11EdgeS003G039082E2LogDown)) + ((q11EdgeS003G039082E2LogK : Rat) * L2.lo))) = q11EdgeS003G039082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G039082E2LogValue : QI := ⟨((-1148589733593 : Rat) / 1099511627776), ((-1148589732985 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G039082E2LogValue_exact : logI q11EdgeS003G039082E2LogArgument = q11EdgeS003G039082E2LogValue := by
  refine q11LogI082_exact q11EdgeS003G039082E2LogArgument q11EdgeS003G039082E2LogK q11EdgeS003G039082E2LogPositive q11EdgeS003G039082E2LogValue q11EdgeS003G039082E2LogK_exact q11EdgeS003G039082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082E2LogArgument = N3.frac (9903552777797055469054956738434718987572081) (28149506860782284146139968527831702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (28149506860782284146139968527831702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28149506860782284146139968527831702024999999 rfl
  have hInt7 : (0 : Int) * 28149506860782284146139968527831702025000000 < (9903552777797055469054956738434718987572081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9903552777797055469054956738434718987572080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G039082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G039082E2LogPositive.lo = N3.frac (-1148589733593) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G039082E2LogPositive.hi = N3.frac (-1148589732985) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G039082E2LogValue.lo = N3.frac (-1148589733593) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G039082E2LogValue.hi = N3.frac (-1148589732985) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1148589733593 : Int) * 1099511627776 = (-1148589733593 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G039082E2LogPositive.lo = q11EdgeS003G039082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1148589732985 : Int) * 1099511627776 = (-1148589732985 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G039082E2LogPositive.hi = q11EdgeS003G039082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G039082E2AtanMagnitude : Rat := ((1374875475528562777241 : Rat) / 2830772015650000000000)
def q11EdgeS003G039082E2AtanReduced : Rat := ((1374875475528562777241 : Rat) / 2830772015650000000000)
def q11EdgeS003G039082E2AtanRatio : Rat := ((-81021064592874445518 : Rat) / 7036419506828562777241)
def q11EdgeS003G039082E2AtanDown : Rat := ((-6330179897 : Rat) / 549755813888)
def q11EdgeS003G039082E2AtanUp : Rat := ((-12660359793 : Rat) / 1099511627776)
def q11EdgeS003G039082E2AtanIndex : Nat := 2
theorem q11EdgeS003G039082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G039082E2AtanArgument = q11EdgeS003G039082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS003G039082E2AtanArgument = N3.frac (1374875475528562777241) (2830772015650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt5 : (0 : Int) * 2830772015650000000000 ≤ (1374875475528562777241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1374875475528562777241 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G039082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G039082E2AtanMagnitude = N3.frac (1374875475528562777241) (2830772015650000000000) := rfl
  have hInt8 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1374875475528562777241 : Int) * 2830772015650000000000 = (1374875475528562777241 : Int) * 2830772015650000000000 := rfl
  have hBridge11 : q11EdgeS003G039082E2AtanArgument = q11EdgeS003G039082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G039082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS003G039082E2AtanMagnitude = q11EdgeS003G039082E2AtanReduced := by
  have hBridge1 : q11EdgeS003G039082E2AtanMagnitude = N3.frac (1374875475528562777241) (2830772015650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (1374875475528562777241 : Int) * 1 ≤ (1 : Int) * 2830772015650000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1455896540121437222759 rfl
  have hBridge6 : q11EdgeS003G039082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G039082E2AtanReduced = N3.frac (1374875475528562777241) (2830772015650000000000) := rfl
  have hInt8 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1374875475528562777241 : Int) * 2830772015650000000000 = (1374875475528562777241 : Int) * 2830772015650000000000 := rfl
  have hBridge11 : q11EdgeS003G039082E2AtanMagnitude = q11EdgeS003G039082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G039082E2AtanIndex_exact : atIdx q11EdgeS003G039082E2AtanReduced = q11EdgeS003G039082E2AtanIndex := by
  have hBridge1 : q11EdgeS003G039082E2AtanReduced = N3.frac (1374875475528562777241) (2830772015650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt12 : (1 : Int) * 2830772015650000000000 ≤ (1374875475528562777241 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8168231788578502217928 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G039082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt24 : (3 : Int) * 2830772015650000000000 ≤ (1374875475528562777241 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2506687757278502217928 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G039082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (1374875475528562777241 : Int) * 8 < (5 : Int) * 2830772015650000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3154856274021497782071 rfl
  have hBridge37 : q11EdgeS003G039082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS003G039082E2AtanIndex]
theorem q11EdgeS003G039082E2AtanRatio_exact : (q11EdgeS003G039082E2AtanReduced - (q11EdgeS003G039082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS003G039082E2AtanReduced * ((q11EdgeS003G039082E2AtanIndex : Rat) / 4)) = q11EdgeS003G039082E2AtanRatio := by
  have hBridge1 : q11EdgeS003G039082E2AtanReduced = N3.frac (1374875475528562777241) (2830772015650000000000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS003G039082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS003G039082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G039082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G039082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1374875475528562777241 : Int) * 2 - (1 : Int) * 2830772015650000000000) * (2830772015650000000000 : Int) = (-40510532296437222759 : Int) * 2830772015650000000000 * 2 := rfl
  have hBridge16 : (q11EdgeS003G039082E2AtanReduced - ((q11EdgeS003G039082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-40510532296437222759) (2830772015650000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5661544031300000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1374875475528562777241 : Int) * (1 : Int) * (5661544031300000000000 : Int) = (1374875475528562777241 : Int) * 2830772015650000000000 * 2 := rfl
  have hBridge22 : (q11EdgeS003G039082E2AtanReduced * ((q11EdgeS003G039082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (1374875475528562777241) (5661544031300000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5661544031300000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5661544031300000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5661544031300000000000 + (1374875475528562777241 : Int) * 1) * (5661544031300000000000 : Int) = (7036419506828562777241 : Int) * 1 * 5661544031300000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G039082E2AtanReduced * ((q11EdgeS003G039082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (7036419506828562777241) (5661544031300000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5661544031300000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7036419506828562777241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7036419506828562777241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-40510532296437222759 : Int) * 5661544031300000000000 * (7036419506828562777241 : Int) = (-81021064592874445518 : Int) * 2830772015650000000000 * (7036419506828562777241 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G039082E2AtanReduced - ((q11EdgeS003G039082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G039082E2AtanReduced * ((q11EdgeS003G039082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-81021064592874445518) (7036419506828562777241) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G039082E2AtanRatio = N3.frac (-81021064592874445518) (7036419506828562777241) := rfl
  have hInt35 : (7036419506828562777241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7036419506828562777241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-81021064592874445518 : Int) * 7036419506828562777241 = (-81021064592874445518 : Int) * 7036419506828562777241 := rfl
  have hBridge38 : ((q11EdgeS003G039082E2AtanReduced - ((q11EdgeS003G039082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G039082E2AtanReduced * ((q11EdgeS003G039082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G039082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G039082E2AtanDown_exact : rdn q11EdgeS003G039082E2AtanRatio = q11EdgeS003G039082E2AtanDown := by
  have hBridge1 : q11EdgeS003G039082E2AtanRatio = N3.frac (-81021064592874445518) (7036419506828562777241) := rfl
  have hInt2 : 0 < (7036419506828562777241 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-12660359794 : Int) * 7036419506828562777241 ≤ (-81021064592874445518 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3313824313497327140386 rfl
  have hInt4 : (-81021064592874445518 : Int) * 1099511627776 < ((-12660359794 : Int)+1) * 7036419506828562777241 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3722595193331235636854 rfl
  have hBridge5 : (rdn q11EdgeS003G039082E2AtanRatio) = N3.frac (-12660359794) 1099511627776 := root129_rdn_cert (-12660359794 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G039082E2AtanDown = N3.frac (-6330179897) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-12660359794 : Int) * 549755813888 = (-6330179897 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G039082E2AtanRatio) = q11EdgeS003G039082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G039082E2AtanUp_exact : rup q11EdgeS003G039082E2AtanRatio = q11EdgeS003G039082E2AtanUp := by
  have hBridge1 : q11EdgeS003G039082E2AtanRatio = N3.frac (-81021064592874445518) (7036419506828562777241) := rfl
  have hInt2 : 0 < (7036419506828562777241 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-12660359793 : Int)-1) * 7036419506828562777241 < (-81021064592874445518 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3313824313497327140385 rfl
  have hInt4 : (-81021064592874445518 : Int) * 1099511627776 ≤ (-12660359793 : Int) * 7036419506828562777241 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3722595193331235636855 rfl
  have hBridge5 : (rup q11EdgeS003G039082E2AtanRatio) = N3.frac (-12660359793) 1099511627776 := root129_rup_cert (-12660359793 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G039082E2AtanUp = N3.frac (-12660359793) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-12660359793 : Int) * 1099511627776 = (-12660359793 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G039082E2AtanRatio) = q11EdgeS003G039082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G039082E2AtanH0 : Rat := ((8737402759982901534817922274130690661552112767847034203422760850449726860893954777305441810749206203572715443545304552437 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G039082E2AtanH1 : Rat := ((9636206204937988783306612548945534251461491407473249170148092118938082625625076973474234668653947 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G039082E2AtanH2 : Rat := ((19129829233538043232052751631960597102042674410699199978746687526319791637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G039082E2AtanH3 : Rat := ((9042108952832139567425274260938690763926650577375 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G039082E2AtanH4 : Rat := ((3324185363342474784066503 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G039082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G039082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G039082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G039082E2AtanP1 : Rat := ((40071177528382930609 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G039082E2AtanP2 : Rat := ((1605699268511181151612434944955309110881 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G039082E2AtanP3 : Rat := ((64342260445706151577991205253351370453673005477780909856529 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G039082E2AtanP4 : Rat := ((2578270140897342226180273791388535465635534741740284908624805548660246752596161 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G039082E2AtanP5 : Rat := ((103314320532026272123860815491528270254128806822960502133499106504737396320821309745331928262792049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G039082E2AtanP6 : Rat := ((4139926479263082375515014366712271642891364648050798076284625072845638393146939698128878630225858422622690143363927841 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G039082E2AtanH6_exact : hsum (-q11EdgeS003G039082E2AtanDown ^ 2) 6 0 = q11EdgeS003G039082E2AtanH6 := by
  have hBridge1 : q11EdgeS003G039082E2AtanDown = N3.frac (-6330179897) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6330179897 : Int) * (-6330179897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (40071177528382930609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G039082E2AtanDown * q11EdgeS003G039082E2AtanDown) = N3.frac (40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082E2AtanDown ^ 2) = (q11EdgeS003G039082E2AtanDown * q11EdgeS003G039082E2AtanDown) := pow_two q11EdgeS003G039082E2AtanDown
  have hBridge8 : (q11EdgeS003G039082E2AtanDown ^ 2) = N3.frac (40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082E2AtanDown ^ 2)) = N3.frac (-40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G039082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G039082E2AtanH5_exact : hsum (-q11EdgeS003G039082E2AtanDown ^ 2) 5 1 = q11EdgeS003G039082E2AtanH5 := by
  have hBridge1 : q11EdgeS003G039082E2AtanDown = N3.frac (-6330179897) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6330179897 : Int) * (-6330179897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (40071177528382930609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G039082E2AtanDown * q11EdgeS003G039082E2AtanDown) = N3.frac (40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082E2AtanDown ^ 2) = (q11EdgeS003G039082E2AtanDown * q11EdgeS003G039082E2AtanDown) := pow_two q11EdgeS003G039082E2AtanDown
  have hBridge8 : (q11EdgeS003G039082E2AtanDown ^ 2) = N3.frac (40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082E2AtanDown ^ 2)) = N3.frac (-40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-40071177528382930609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G039082E2AtanDown ^ 2)) * q11EdgeS003G039082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G039082E2AtanDown ^ 2)) * q11EdgeS003G039082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G039082E2AtanDown ^ 2)) * q11EdgeS003G039082E2AtanH6)) = q11EdgeS003G039082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082E2AtanDown ^ 2) 5 0 q11EdgeS003G039082E2AtanH6 q11EdgeS003G039082E2AtanH5 q11EdgeS003G039082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d3c77891c6afb601 : q11EdgeS003G039082E2AtanH4 = N3.frac (3324185363342474784066503) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G039082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082E2AtanH4_exact : hsum (-q11EdgeS003G039082E2AtanDown ^ 2) 4 2 = q11EdgeS003G039082E2AtanH4 := by
  have hBridge1 : q11EdgeS003G039082E2AtanDown = N3.frac (-6330179897) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6330179897 : Int) * (-6330179897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (40071177528382930609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G039082E2AtanDown * q11EdgeS003G039082E2AtanDown) = N3.frac (40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082E2AtanDown ^ 2) = (q11EdgeS003G039082E2AtanDown * q11EdgeS003G039082E2AtanDown) := pow_two q11EdgeS003G039082E2AtanDown
  have hBridge8 : (q11EdgeS003G039082E2AtanDown ^ 2) = N3.frac (40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082E2AtanDown ^ 2)) = N3.frac (-40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082E2AtanH4 = N3.frac (3324185363342474784066503) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d3c77891c6afb601
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-40071177528382930609 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-40071177528382930609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G039082E2AtanDown ^ 2)) * q11EdgeS003G039082E2AtanH5) = N3.frac (-40071177528382930609) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-40071177528382930609 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324185363342474784066503 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G039082E2AtanDown ^ 2)) * q11EdgeS003G039082E2AtanH5)) = N3.frac (3324185363342474784066503) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324185363342474784066503 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324185363342474784066503 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G039082E2AtanDown ^ 2)) * q11EdgeS003G039082E2AtanH5)) = q11EdgeS003G039082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082E2AtanDown ^ 2) 4 1 q11EdgeS003G039082E2AtanH5 q11EdgeS003G039082E2AtanH4 q11EdgeS003G039082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c1ba87b7aab45090 : q11EdgeS003G039082E2AtanH3 = N3.frac (9042108952832139567425274260938690763926650577375) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G039082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082E2AtanH3_exact : hsum (-q11EdgeS003G039082E2AtanDown ^ 2) 3 3 = q11EdgeS003G039082E2AtanH3 := by
  have hBridge1 : q11EdgeS003G039082E2AtanDown = N3.frac (-6330179897) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6330179897 : Int) * (-6330179897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (40071177528382930609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G039082E2AtanDown * q11EdgeS003G039082E2AtanDown) = N3.frac (40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082E2AtanDown ^ 2) = (q11EdgeS003G039082E2AtanDown * q11EdgeS003G039082E2AtanDown) := pow_two q11EdgeS003G039082E2AtanDown
  have hBridge8 : (q11EdgeS003G039082E2AtanDown ^ 2) = N3.frac (40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082E2AtanDown ^ 2)) = N3.frac (-40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082E2AtanH3 = N3.frac (9042108952832139567425274260938690763926650577375) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c1ba87b7aab45090
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082E2AtanH4 = N3.frac (3324185363342474784066503) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d3c77891c6afb601
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-40071177528382930609 : Int) * (3324185363342474784066503 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-133204021831748422860805927615774313490290327 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082E2AtanDown ^ 2)) * q11EdgeS003G039082E2AtanH4) = N3.frac (-133204021831748422860805927615774313490290327) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-133204021831748422860805927615774313490290327 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042108952832139567425274260938690763926650577375 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G039082E2AtanDown ^ 2)) * q11EdgeS003G039082E2AtanH4)) = N3.frac (9042108952832139567425274260938690763926650577375) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042108952832139567425274260938690763926650577375 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042108952832139567425274260938690763926650577375 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G039082E2AtanDown ^ 2)) * q11EdgeS003G039082E2AtanH4)) = q11EdgeS003G039082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082E2AtanDown ^ 2) 3 2 q11EdgeS003G039082E2AtanH4 q11EdgeS003G039082E2AtanH3 q11EdgeS003G039082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b8e1b6949edd056c : q11EdgeS003G039082E2AtanH2 = N3.frac (19129829233538043232052751631960597102042674410699199978746687526319791637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G039082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082E2AtanH2_exact : hsum (-q11EdgeS003G039082E2AtanDown ^ 2) 2 4 = q11EdgeS003G039082E2AtanH2 := by
  have hBridge1 : q11EdgeS003G039082E2AtanDown = N3.frac (-6330179897) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6330179897 : Int) * (-6330179897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (40071177528382930609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G039082E2AtanDown * q11EdgeS003G039082E2AtanDown) = N3.frac (40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082E2AtanDown ^ 2) = (q11EdgeS003G039082E2AtanDown * q11EdgeS003G039082E2AtanDown) := pow_two q11EdgeS003G039082E2AtanDown
  have hBridge8 : (q11EdgeS003G039082E2AtanDown ^ 2) = N3.frac (40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082E2AtanDown ^ 2)) = N3.frac (-40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082E2AtanH2 = N3.frac (19129829233538043232052751631960597102042674410699199978746687526319791637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b8e1b6949edd056c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082E2AtanH3 = N3.frac (9042108952832139567425274260938690763926650577375) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c1ba87b7aab45090
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-40071177528382930609 : Int) * (9042108952832139567425274260938690763926650577375 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-362327953079917343278323654263490430359932031422310432765924410371375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082E2AtanDown ^ 2)) * q11EdgeS003G039082E2AtanH3) = N3.frac (-362327953079917343278323654263490430359932031422310432765924410371375) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-362327953079917343278323654263490430359932031422310432765924410371375 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19129829233538043232052751631960597102042674410699199978746687526319791637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G039082E2AtanDown ^ 2)) * q11EdgeS003G039082E2AtanH3)) = N3.frac (19129829233538043232052751631960597102042674410699199978746687526319791637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19129829233538043232052751631960597102042674410699199978746687526319791637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19129829233538043232052751631960597102042674410699199978746687526319791637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G039082E2AtanDown ^ 2)) * q11EdgeS003G039082E2AtanH3)) = q11EdgeS003G039082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082E2AtanDown ^ 2) 2 3 q11EdgeS003G039082E2AtanH3 q11EdgeS003G039082E2AtanH2 q11EdgeS003G039082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9605eab620d9eac8 : q11EdgeS003G039082E2AtanH1 = N3.frac (9636206204937988783306612548945534251461491407473249170148092118938082625625076973474234668653947) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G039082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082E2AtanH1_exact : hsum (-q11EdgeS003G039082E2AtanDown ^ 2) 1 5 = q11EdgeS003G039082E2AtanH1 := by
  have hBridge1 : q11EdgeS003G039082E2AtanDown = N3.frac (-6330179897) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6330179897 : Int) * (-6330179897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (40071177528382930609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G039082E2AtanDown * q11EdgeS003G039082E2AtanDown) = N3.frac (40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082E2AtanDown ^ 2) = (q11EdgeS003G039082E2AtanDown * q11EdgeS003G039082E2AtanDown) := pow_two q11EdgeS003G039082E2AtanDown
  have hBridge8 : (q11EdgeS003G039082E2AtanDown ^ 2) = N3.frac (40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082E2AtanDown ^ 2)) = N3.frac (-40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082E2AtanH1 = N3.frac (9636206204937988783306612548945534251461491407473249170148092118938082625625076973474234668653947) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9605eab620d9eac8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082E2AtanH2 = N3.frac (19129829233538043232052751631960597102042674410699199978746687526319791637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b8e1b6949edd056c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-40071177528382930609 : Int) * (19129829233538043232052751631960597102042674410699199978746687526319791637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-766554783304752499051789436624703093679386753055319261412010103572777799297383074676309516933 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082E2AtanDown ^ 2)) * q11EdgeS003G039082E2AtanH2) = N3.frac (-766554783304752499051789436624703093679386753055319261412010103572777799297383074676309516933) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-766554783304752499051789436624703093679386753055319261412010103572777799297383074676309516933 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636206204937988783306612548945534251461491407473249170148092118938082625625076973474234668653947 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G039082E2AtanDown ^ 2)) * q11EdgeS003G039082E2AtanH2)) = N3.frac (9636206204937988783306612548945534251461491407473249170148092118938082625625076973474234668653947) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636206204937988783306612548945534251461491407473249170148092118938082625625076973474234668653947 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636206204937988783306612548945534251461491407473249170148092118938082625625076973474234668653947 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G039082E2AtanDown ^ 2)) * q11EdgeS003G039082E2AtanH2)) = q11EdgeS003G039082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082E2AtanDown ^ 2) 1 4 q11EdgeS003G039082E2AtanH2 q11EdgeS003G039082E2AtanH1 q11EdgeS003G039082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2022214fcaa8c57e : q11EdgeS003G039082E2AtanH0 = N3.frac (8737402759982901534817922274130690661552112767847034203422760850449726860893954777305441810749206203572715443545304552437) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G039082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082E2AtanH0_exact : hsum (-q11EdgeS003G039082E2AtanDown ^ 2) 0 6 = q11EdgeS003G039082E2AtanH0 := by
  have hBridge1 : q11EdgeS003G039082E2AtanDown = N3.frac (-6330179897) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6330179897 : Int) * (-6330179897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (40071177528382930609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G039082E2AtanDown * q11EdgeS003G039082E2AtanDown) = N3.frac (40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082E2AtanDown ^ 2) = (q11EdgeS003G039082E2AtanDown * q11EdgeS003G039082E2AtanDown) := pow_two q11EdgeS003G039082E2AtanDown
  have hBridge8 : (q11EdgeS003G039082E2AtanDown ^ 2) = N3.frac (40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082E2AtanDown ^ 2)) = N3.frac (-40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082E2AtanH0 = N3.frac (8737402759982901534817922274130690661552112767847034203422760850449726860893954777305441810749206203572715443545304552437) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2022214fcaa8c57e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082E2AtanH1 = N3.frac (9636206204937988783306612548945534251461491407473249170148092118938082625625076973474234668653947) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9605eab620d9eac8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-40071177528382930609 : Int) * (9636206204937988783306612548945534251461491407473249170148092118938082625625076973474234668653947 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-386134129538175297077658477157135862370212771383249661452694875804399153266647881785873934072688932562379585134963723 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082E2AtanDown ^ 2)) * q11EdgeS003G039082E2AtanH1) = N3.frac (-386134129538175297077658477157135862370212771383249661452694875804399153266647881785873934072688932562379585134963723) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-386134129538175297077658477157135862370212771383249661452694875804399153266647881785873934072688932562379585134963723 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737402759982901534817922274130690661552112767847034203422760850449726860893954777305441810749206203572715443545304552437 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G039082E2AtanDown ^ 2)) * q11EdgeS003G039082E2AtanH1)) = N3.frac (8737402759982901534817922274130690661552112767847034203422760850449726860893954777305441810749206203572715443545304552437) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737402759982901534817922274130690661552112767847034203422760850449726860893954777305441810749206203572715443545304552437 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737402759982901534817922274130690661552112767847034203422760850449726860893954777305441810749206203572715443545304552437 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G039082E2AtanDown ^ 2)) * q11EdgeS003G039082E2AtanH1)) = q11EdgeS003G039082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082E2AtanDown ^ 2) 0 5 q11EdgeS003G039082E2AtanH1 q11EdgeS003G039082E2AtanH0 q11EdgeS003G039082E2AtanH1_exact hBridge33
theorem q11EdgeS003G039082E2AtanP0_exact : (q11EdgeS003G039082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G039082E2AtanP0 := by
  have hBridge1 : q11EdgeS003G039082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G039082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c819c3f71a2fb48c : q11EdgeS003G039082E2AtanP1 = N3.frac (40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G039082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082E2AtanP1_exact : (q11EdgeS003G039082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G039082E2AtanP1 := by
  have hBridge1 : q11EdgeS003G039082E2AtanP1 = N3.frac (40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c819c3f71a2fb48c
  have hBridge2 : q11EdgeS003G039082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G039082E2AtanDown = N3.frac (-6330179897) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6330179897 : Int) * (-6330179897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (40071177528382930609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G039082E2AtanDown * q11EdgeS003G039082E2AtanDown) = N3.frac (40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082E2AtanDown ^ 2) = (q11EdgeS003G039082E2AtanDown * q11EdgeS003G039082E2AtanDown) := pow_two q11EdgeS003G039082E2AtanDown
  have hBridge10 : (q11EdgeS003G039082E2AtanDown ^ 2) = N3.frac (40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (40071177528382930609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (40071177528382930609 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082E2AtanP0 * (q11EdgeS003G039082E2AtanDown ^ 2)) = N3.frac (40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40071177528382930609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (40071177528382930609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082E2AtanP0 * (q11EdgeS003G039082E2AtanDown ^ 2)) = q11EdgeS003G039082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082E2AtanDown ^ 2) 0 q11EdgeS003G039082E2AtanP0 q11EdgeS003G039082E2AtanP1 q11EdgeS003G039082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2bebcb631a96b6c9 : q11EdgeS003G039082E2AtanP2 = N3.frac (1605699268511181151612434944955309110881) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G039082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082E2AtanP2_exact : (q11EdgeS003G039082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G039082E2AtanP2 := by
  have hBridge1 : q11EdgeS003G039082E2AtanP2 = N3.frac (1605699268511181151612434944955309110881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2bebcb631a96b6c9
  have hBridge2 : q11EdgeS003G039082E2AtanP1 = N3.frac (40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c819c3f71a2fb48c
  have hBridge3 : q11EdgeS003G039082E2AtanDown = N3.frac (-6330179897) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6330179897 : Int) * (-6330179897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (40071177528382930609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G039082E2AtanDown * q11EdgeS003G039082E2AtanDown) = N3.frac (40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082E2AtanDown ^ 2) = (q11EdgeS003G039082E2AtanDown * q11EdgeS003G039082E2AtanDown) := pow_two q11EdgeS003G039082E2AtanDown
  have hBridge10 : (q11EdgeS003G039082E2AtanDown ^ 2) = N3.frac (40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40071177528382930609 : Int) * (40071177528382930609 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1605699268511181151612434944955309110881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082E2AtanP1 * (q11EdgeS003G039082E2AtanDown ^ 2)) = N3.frac (1605699268511181151612434944955309110881) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1605699268511181151612434944955309110881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1605699268511181151612434944955309110881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082E2AtanP1 * (q11EdgeS003G039082E2AtanDown ^ 2)) = q11EdgeS003G039082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082E2AtanDown ^ 2) 1 q11EdgeS003G039082E2AtanP1 q11EdgeS003G039082E2AtanP2 q11EdgeS003G039082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a20845b7d0baf0bf : q11EdgeS003G039082E2AtanP3 = N3.frac (64342260445706151577991205253351370453673005477780909856529) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G039082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082E2AtanP3_exact : (q11EdgeS003G039082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G039082E2AtanP3 := by
  have hBridge1 : q11EdgeS003G039082E2AtanP3 = N3.frac (64342260445706151577991205253351370453673005477780909856529) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a20845b7d0baf0bf
  have hBridge2 : q11EdgeS003G039082E2AtanP2 = N3.frac (1605699268511181151612434944955309110881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2bebcb631a96b6c9
  have hBridge3 : q11EdgeS003G039082E2AtanDown = N3.frac (-6330179897) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6330179897 : Int) * (-6330179897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (40071177528382930609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G039082E2AtanDown * q11EdgeS003G039082E2AtanDown) = N3.frac (40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082E2AtanDown ^ 2) = (q11EdgeS003G039082E2AtanDown * q11EdgeS003G039082E2AtanDown) := pow_two q11EdgeS003G039082E2AtanDown
  have hBridge10 : (q11EdgeS003G039082E2AtanDown ^ 2) = N3.frac (40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1605699268511181151612434944955309110881 : Int) * (40071177528382930609 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (64342260445706151577991205253351370453673005477780909856529 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082E2AtanP2 * (q11EdgeS003G039082E2AtanDown ^ 2)) = N3.frac (64342260445706151577991205253351370453673005477780909856529) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64342260445706151577991205253351370453673005477780909856529 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (64342260445706151577991205253351370453673005477780909856529 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082E2AtanP2 * (q11EdgeS003G039082E2AtanDown ^ 2)) = q11EdgeS003G039082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082E2AtanDown ^ 2) 2 q11EdgeS003G039082E2AtanP2 q11EdgeS003G039082E2AtanP3 q11EdgeS003G039082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_911289b0cd7d52b4 : q11EdgeS003G039082E2AtanP4 = N3.frac (2578270140897342226180273791388535465635534741740284908624805548660246752596161) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G039082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082E2AtanP4_exact : (q11EdgeS003G039082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G039082E2AtanP4 := by
  have hBridge1 : q11EdgeS003G039082E2AtanP4 = N3.frac (2578270140897342226180273791388535465635534741740284908624805548660246752596161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_911289b0cd7d52b4
  have hBridge2 : q11EdgeS003G039082E2AtanP3 = N3.frac (64342260445706151577991205253351370453673005477780909856529) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a20845b7d0baf0bf
  have hBridge3 : q11EdgeS003G039082E2AtanDown = N3.frac (-6330179897) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6330179897 : Int) * (-6330179897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (40071177528382930609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G039082E2AtanDown * q11EdgeS003G039082E2AtanDown) = N3.frac (40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082E2AtanDown ^ 2) = (q11EdgeS003G039082E2AtanDown * q11EdgeS003G039082E2AtanDown) := pow_two q11EdgeS003G039082E2AtanDown
  have hBridge10 : (q11EdgeS003G039082E2AtanDown ^ 2) = N3.frac (40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (64342260445706151577991205253351370453673005477780909856529 : Int) * (40071177528382930609 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2578270140897342226180273791388535465635534741740284908624805548660246752596161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082E2AtanP3 * (q11EdgeS003G039082E2AtanDown ^ 2)) = N3.frac (2578270140897342226180273791388535465635534741740284908624805548660246752596161) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2578270140897342226180273791388535465635534741740284908624805548660246752596161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2578270140897342226180273791388535465635534741740284908624805548660246752596161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082E2AtanP3 * (q11EdgeS003G039082E2AtanDown ^ 2)) = q11EdgeS003G039082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082E2AtanDown ^ 2) 3 q11EdgeS003G039082E2AtanP3 q11EdgeS003G039082E2AtanP4 q11EdgeS003G039082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2a7440725466a31f : q11EdgeS003G039082E2AtanP5 = N3.frac (103314320532026272123860815491528270254128806822960502133499106504737396320821309745331928262792049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G039082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082E2AtanP5_exact : (q11EdgeS003G039082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G039082E2AtanP5 := by
  have hBridge1 : q11EdgeS003G039082E2AtanP5 = N3.frac (103314320532026272123860815491528270254128806822960502133499106504737396320821309745331928262792049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2a7440725466a31f
  have hBridge2 : q11EdgeS003G039082E2AtanP4 = N3.frac (2578270140897342226180273791388535465635534741740284908624805548660246752596161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_911289b0cd7d52b4
  have hBridge3 : q11EdgeS003G039082E2AtanDown = N3.frac (-6330179897) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6330179897 : Int) * (-6330179897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (40071177528382930609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G039082E2AtanDown * q11EdgeS003G039082E2AtanDown) = N3.frac (40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082E2AtanDown ^ 2) = (q11EdgeS003G039082E2AtanDown * q11EdgeS003G039082E2AtanDown) := pow_two q11EdgeS003G039082E2AtanDown
  have hBridge10 : (q11EdgeS003G039082E2AtanDown ^ 2) = N3.frac (40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2578270140897342226180273791388535465635534741740284908624805548660246752596161 : Int) * (40071177528382930609 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (103314320532026272123860815491528270254128806822960502133499106504737396320821309745331928262792049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082E2AtanP4 * (q11EdgeS003G039082E2AtanDown ^ 2)) = N3.frac (103314320532026272123860815491528270254128806822960502133499106504737396320821309745331928262792049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (103314320532026272123860815491528270254128806822960502133499106504737396320821309745331928262792049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (103314320532026272123860815491528270254128806822960502133499106504737396320821309745331928262792049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082E2AtanP4 * (q11EdgeS003G039082E2AtanDown ^ 2)) = q11EdgeS003G039082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082E2AtanDown ^ 2) 4 q11EdgeS003G039082E2AtanP4 q11EdgeS003G039082E2AtanP5 q11EdgeS003G039082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1bc3845ce8dfb839 : q11EdgeS003G039082E2AtanP6 = N3.frac (4139926479263082375515014366712271642891364648050798076284625072845638393146939698128878630225858422622690143363927841) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G039082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082E2AtanP6_exact : (q11EdgeS003G039082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G039082E2AtanP6 := by
  have hBridge1 : q11EdgeS003G039082E2AtanP6 = N3.frac (4139926479263082375515014366712271642891364648050798076284625072845638393146939698128878630225858422622690143363927841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1bc3845ce8dfb839
  have hBridge2 : q11EdgeS003G039082E2AtanP5 = N3.frac (103314320532026272123860815491528270254128806822960502133499106504737396320821309745331928262792049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2a7440725466a31f
  have hBridge3 : q11EdgeS003G039082E2AtanDown = N3.frac (-6330179897) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6330179897 : Int) * (-6330179897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (40071177528382930609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G039082E2AtanDown * q11EdgeS003G039082E2AtanDown) = N3.frac (40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082E2AtanDown ^ 2) = (q11EdgeS003G039082E2AtanDown * q11EdgeS003G039082E2AtanDown) := pow_two q11EdgeS003G039082E2AtanDown
  have hBridge10 : (q11EdgeS003G039082E2AtanDown ^ 2) = N3.frac (40071177528382930609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (103314320532026272123860815491528270254128806822960502133499106504737396320821309745331928262792049 : Int) * (40071177528382930609 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (4139926479263082375515014366712271642891364648050798076284625072845638393146939698128878630225858422622690143363927841 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082E2AtanP5 * (q11EdgeS003G039082E2AtanDown ^ 2)) = N3.frac (4139926479263082375515014366712271642891364648050798076284625072845638393146939698128878630225858422622690143363927841) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4139926479263082375515014366712271642891364648050798076284625072845638393146939698128878630225858422622690143363927841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (4139926479263082375515014366712271642891364648050798076284625072845638393146939698128878630225858422622690143363927841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082E2AtanP5 * (q11EdgeS003G039082E2AtanDown ^ 2)) = q11EdgeS003G039082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082E2AtanDown ^ 2) 5 q11EdgeS003G039082E2AtanP5 q11EdgeS003G039082E2AtanP6 q11EdgeS003G039082E2AtanP5_exact hBridge19
def q11EdgeS003G039082E2AtanSeries : QI := ⟨((-217310855703830665537839862242262129759854473317709370251965537570080804622104302268746793213055361655535037087679382679077891827833635696793867333406788513 : Rat) / (45045 * 2 ^ 507)), ((-217310855686665240312133641805361038120859154244194126498966024952907930411073220003141854545596620170403501965630382443805256140627222651518246844840834143 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G039082E2AtanShifted : QI := ⟨((813806679907930184471630142621439626663221260874365715473622197028642571517305266842039533604348445109299156235717102503668389324526900514403130961526884491380191884193839 : Rat) / (4295825958251953125 * 2 ^ 507)), ((162761335981913441398044973170518324475623732302205753069411713168632989238070318968690936335612291519851303462597102549310165064594896815075025548721468026317327887398493 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS003G039082E2AtanPositive : QI := ⟨((813806679907930184471630142621439626663221260874365715473622197028642571517305266842039533604348445109299156235717102503668389324526900514403130961526884491380191884193839 : Rat) / (4295825958251953125 * 2 ^ 507)), ((162761335981913441398044973170518324475623732302205753069411713168632989238070318968690936335612291519851303462597102549310165064594896815075025548721468026317327887398493 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS003G039082E2AtanValue : QI := ⟨((248563068485 : Rat) / 549755813888), ((124281534243 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_3e428400b702a880 : q11EdgeS003G039082E2AtanSeries.lo = N3.frac (-217310855703830665537839862242262129759854473317709370251965537570080804622104302268746793213055361655535037087679382679077891827833635696793867333406788513) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G039082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fe443456cd3d5bef : q11EdgeS003G039082E2AtanSeries.hi = N3.frac (-217310855686665240312133641805361038120859154244194126498966024952907930411073220003141854545596620170403501965630382443805256140627222651518246844840834143) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G039082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082E2AtanSeries_exact : atser q11EdgeS003G039082E2AtanRatio = q11EdgeS003G039082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G039082E2AtanRatio q11EdgeS003G039082E2AtanDown q11EdgeS003G039082E2AtanUp q11EdgeS003G039082E2AtanH0 q11EdgeS003G039082E2AtanP6 q11EdgeS003G039082E2AtanSeries
    q11EdgeS003G039082E2AtanDown_exact q11EdgeS003G039082E2AtanUp_exact q11EdgeS003G039082E2AtanH0_exact q11EdgeS003G039082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082E2AtanDown = N3.frac (-6330179897) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G039082E2AtanUp = N3.frac (-12660359793) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G039082E2AtanH0 = N3.frac (8737402759982901534817922274130690661552112767847034203422760850449726860893954777305441810749206203572715443545304552437) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2022214fcaa8c57e
  have hBridge7 : q11EdgeS003G039082E2AtanP6 = N3.frac (4139926479263082375515014366712271642891364648050798076284625072845638393146939698128878630225858422622690143363927841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1bc3845ce8dfb839
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-6330179897 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6330179896 rfl
  have hBridge11 : q11EdgeS003G039082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-6330179897 : Int) * (8737402759982901534817922274130690661552112767847034203422760850449726860893954777305441810749206203572715443545304552437 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-55309331303236079359434857135010621176482815060902323885578169327755484383971827980126019579107903618563692878431925286579279758989 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G039082E2AtanDown * q11EdgeS003G039082E2AtanH0) = N3.frac (-55309331303236079359434857135010621176482815060902323885578169327755484383971827980126019579107903618563692878431925286579279758989) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G039082E2AtanDown) = N3.frac (6330179897) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-6330179897) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (6330179897 : Int) * (4139926479263082375515014366712271642891364648050798076284625072845638393146939698128878630225858422622690143363927841 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (26206479374089151427740148965828207937034079449987642217303206086309620740430140244166676020208625556454283161582383974056812377 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G039082E2AtanDown) * q11EdgeS003G039082E2AtanP6) = N3.frac (26206479374089151427740148965828207937034079449987642217303206086309620740430140244166676020208625556454283161582383974056812377) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (26206479374089151427740148965828207937034079449987642217303206086309620740430140244166676020208625556454283161582383974056812377 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (26206479374089151427740148965828207937034079449987642217303206086309620740430140244166676020208625556454283161582383974056812377 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G039082E2AtanDown) * q11EdgeS003G039082E2AtanP6) / (13 : Rat)) = N3.frac (26206479374089151427740148965828207937034079449987642217303206086309620740430140244166676020208625556454283161582383974056812377) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-55309331303236079359434857135010621176482815060902323885578169327755484383971827980126019579107903618563692878431925286579279758989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (26206479374089151427740148965828207937034079449987642217303206086309620740430140244166676020208625556454283161582383974056812377 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-217310855703830665537839862242262129759854473317709370251965537570080804622104302268746793213055361655535037087679382679077891827833635696793867333406788513 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G039082E2AtanDown * q11EdgeS003G039082E2AtanH0) - (((-q11EdgeS003G039082E2AtanDown) * q11EdgeS003G039082E2AtanP6) / (13 : Rat))) = N3.frac (-217310855703830665537839862242262129759854473317709370251965537570080804622104302268746793213055361655535037087679382679077891827833635696793867333406788513) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-55309331303236079359434857135010621176482815060902323885578169327755484383971827980126019579107903618563692878431925286579279758989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (26206479374089151427740148965828207937034079449987642217303206086309620740430140244166676020208625556454283161582383974056812377 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-217310855703830665537839680631360067322035079078477037062484533923910216207743736357528615087383630474663145012614562633302785599651325930872927119697015903 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G039082E2AtanDown * q11EdgeS003G039082E2AtanH0) + (((-q11EdgeS003G039082E2AtanDown) * q11EdgeS003G039082E2AtanP6) / (13 : Rat))) = N3.frac (-217310855703830665537839680631360067322035079078477037062484533923910216207743736357528615087383630474663145012614562633302785599651325930872927119697015903) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-12660359793 : Int) * 549755813888 - (-6330179897 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G039082E2AtanUp - q11EdgeS003G039082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-217310855703830665537839680631360067322035079078477037062484533923910216207743736357528615087383630474663145012614562633302785599651325930872927119697015903 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-217310855686665240312133641805361038120859154244194126498966024952907930411073220003141854545596620170403501965630382443805256140627222651518246844840834143 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G039082E2AtanDown * q11EdgeS003G039082E2AtanH0) + (((-q11EdgeS003G039082E2AtanDown) * q11EdgeS003G039082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G039082E2AtanUp - q11EdgeS003G039082E2AtanDown)) = N3.frac (-217310855686665240312133641805361038120859154244194126498966024952907930411073220003141854545596620170403501965630382443805256140627222651518246844840834143) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G039082E2AtanSeries.lo = N3.frac (-217310855703830665537839862242262129759854473317709370251965537570080804622104302268746793213055361655535037087679382679077891827833635696793867333406788513) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e428400b702a880
  have hBridge53 : q11EdgeS003G039082E2AtanSeries.hi = N3.frac (-217310855686665240312133641805361038120859154244194126498966024952907930411073220003141854545596620170403501965630382443805256140627222651518246844840834143) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fe443456cd3d5bef
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-217310855703830665537839862242262129759854473317709370251965537570080804622104302268746793213055361655535037087679382679077891827833635696793867333406788513 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-217310855703830665537839862242262129759854473317709370251965537570080804622104302268746793213055361655535037087679382679077891827833635696793867333406788513 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G039082E2AtanDown * q11EdgeS003G039082E2AtanH0) - (((-q11EdgeS003G039082E2AtanDown) * q11EdgeS003G039082E2AtanP6) / (13 : Rat))) = q11EdgeS003G039082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-217310855686665240312133641805361038120859154244194126498966024952907930411073220003141854545596620170403501965630382443805256140627222651518246844840834143 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-217310855686665240312133641805361038120859154244194126498966024952907930411073220003141854545596620170403501965630382443805256140627222651518246844840834143 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G039082E2AtanDown * q11EdgeS003G039082E2AtanH0) + (((-q11EdgeS003G039082E2AtanDown) * q11EdgeS003G039082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G039082E2AtanUp - q11EdgeS003G039082E2AtanDown)) = q11EdgeS003G039082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_5fb3579344084401 : q11EdgeS003G039082E2AtanShifted.lo = N3.frac (813806679907930184471630142621439626663221260874365715473622197028642571517305266842039533604348445109299156235717102503668389324526900514403130961526884491380191884193839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G039082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8ca343bf6b9be2a4 : q11EdgeS003G039082E2AtanShifted.hi = N3.frac (162761335981913441398044973170518324475623732302205753069411713168632989238070318968690936335612291519851303462597102549310165064594896815075025548721468026317327887398493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G039082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082E2AtanShifted_exact : atanS q11EdgeS003G039082E2AtanReduced = q11EdgeS003G039082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G039082E2AtanReduced q11EdgeS003G039082E2AtanRatio q11EdgeS003G039082E2AtanIndex q11EdgeS003G039082E2AtanSeries q11EdgeS003G039082E2AtanShifted
    q11EdgeS003G039082E2AtanIndex_exact q11EdgeS003G039082E2AtanRatio_exact q11EdgeS003G039082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G039082E2AtanSeries.lo = N3.frac (-217310855703830665537839862242262129759854473317709370251965537570080804622104302268746793213055361655535037087679382679077891827833635696793867333406788513) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e428400b702a880
  have hBridge9 : q11EdgeS003G039082E2AtanSeries.hi = N3.frac (-217310855686665240312133641805361038120859154244194126498966024952907930411073220003141854545596620170403501965630382443805256140627222651518246844840834143) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fe443456cd3d5bef
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-217310855703830665537839862242262129759854473317709370251965537570080804622104302268746793213055361655535037087679382679077891827833635696793867333406788513 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (813806679907930184471630142621439626663221260874365715473622197028642571517305266842039533604348445109299156235717102503668389324526900514403130961526884491380191884193839 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS003G039082E2AtanSeries.lo) = N3.frac (813806679907930184471630142621439626663221260874365715473622197028642571517305266842039533604348445109299156235717102503668389324526900514403130961526884491380191884193839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-217310855686665240312133641805361038120859154244194126498966024952907930411073220003141854545596620170403501965630382443805256140627222651518246844840834143 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (162761335981913441398044973170518324475623732302205753069411713168632989238070318968690936335612291519851303462597102549310165064594896815075025548721468026317327887398493 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS003G039082E2AtanSeries.hi) = N3.frac (162761335981913441398044973170518324475623732302205753069411713168632989238070318968690936335612291519851303462597102549310165064594896815075025548721468026317327887398493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G039082E2AtanShifted.lo = N3.frac (813806679907930184471630142621439626663221260874365715473622197028642571517305266842039533604348445109299156235717102503668389324526900514403130961526884491380191884193839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5fb3579344084401
  have hBridge21 : q11EdgeS003G039082E2AtanShifted.hi = N3.frac (162761335981913441398044973170518324475623732302205753069411713168632989238070318968690936335612291519851303462597102549310165064594896815075025548721468026317327887398493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8ca343bf6b9be2a4
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (813806679907930184471630142621439626663221260874365715473622197028642571517305266842039533604348445109299156235717102503668389324526900514403130961526884491380191884193839 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (813806679907930184471630142621439626663221260874365715473622197028642571517305266842039533604348445109299156235717102503668389324526900514403130961526884491380191884193839 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS003G039082E2AtanSeries.lo) = q11EdgeS003G039082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (162761335981913441398044973170518324475623732302205753069411713168632989238070318968690936335612291519851303462597102549310165064594896815075025548721468026317327887398493 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (162761335981913441398044973170518324475623732302205753069411713168632989238070318968690936335612291519851303462597102549310165064594896815075025548721468026317327887398493 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS003G039082E2AtanSeries.hi) = q11EdgeS003G039082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G039082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_94cedd0891adfbd4 : q11EdgeS003G039082E2AtanPositive.lo = N3.frac (813806679907930184471630142621439626663221260874365715473622197028642571517305266842039533604348445109299156235717102503668389324526900514403130961526884491380191884193839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G039082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_620858e844ad05c2 : q11EdgeS003G039082E2AtanPositive.hi = N3.frac (162761335981913441398044973170518324475623732302205753069411713168632989238070318968690936335612291519851303462597102549310165064594896815075025548721468026317327887398493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G039082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082E2AtanPositive_exact : atanP q11EdgeS003G039082E2AtanMagnitude = q11EdgeS003G039082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G039082E2AtanMagnitude q11EdgeS003G039082E2AtanReduced q11EdgeS003G039082E2AtanShifted q11EdgeS003G039082E2AtanPositive
    q11EdgeS003G039082E2AtanReduced_exact q11EdgeS003G039082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082E2AtanMagnitude = N3.frac (1374875475528562777241) (2830772015650000000000) := rfl
  have hInt5 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (1374875475528562777241 : Int) * 1 ≤ (1 : Int) * 2830772015650000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1455896540121437222759 rfl
  have hBridge8 : q11EdgeS003G039082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G039082E2AtanShifted.lo = N3.frac (813806679907930184471630142621439626663221260874365715473622197028642571517305266842039533604348445109299156235717102503668389324526900514403130961526884491380191884193839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5fb3579344084401
  have hBridge10 : q11EdgeS003G039082E2AtanShifted.hi = N3.frac (162761335981913441398044973170518324475623732302205753069411713168632989238070318968690936335612291519851303462597102549310165064594896815075025548721468026317327887398493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8ca343bf6b9be2a4
  have hBridge11 : q11EdgeS003G039082E2AtanPositive.lo = N3.frac (813806679907930184471630142621439626663221260874365715473622197028642571517305266842039533604348445109299156235717102503668389324526900514403130961526884491380191884193839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_94cedd0891adfbd4
  have hBridge12 : q11EdgeS003G039082E2AtanPositive.hi = N3.frac (162761335981913441398044973170518324475623732302205753069411713168632989238070318968690936335612291519851303462597102549310165064594896815075025548721468026317327887398493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_620858e844ad05c2
  have hInt13 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (813806679907930184471630142621439626663221260874365715473622197028642571517305266842039533604348445109299156235717102503668389324526900514403130961526884491380191884193839 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (813806679907930184471630142621439626663221260874365715473622197028642571517305266842039533604348445109299156235717102503668389324526900514403130961526884491380191884193839 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS003G039082E2AtanShifted.lo = q11EdgeS003G039082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (162761335981913441398044973170518324475623732302205753069411713168632989238070318968690936335612291519851303462597102549310165064594896815075025548721468026317327887398493 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (162761335981913441398044973170518324475623732302205753069411713168632989238070318968690936335612291519851303462597102549310165064594896815075025548721468026317327887398493 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS003G039082E2AtanShifted.hi = q11EdgeS003G039082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS003G039082E2AtanValue_exact : atanI q11EdgeS003G039082E2AtanArgument = q11EdgeS003G039082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G039082E2AtanArgument q11EdgeS003G039082E2AtanMagnitude q11EdgeS003G039082E2AtanPositive q11EdgeS003G039082E2AtanValue
    q11EdgeS003G039082E2AtanMagnitude_exact q11EdgeS003G039082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082E2AtanArgument = N3.frac (1374875475528562777241) (2830772015650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt7 : (0 : Int) * 2830772015650000000000 ≤ (1374875475528562777241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1374875475528562777241 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G039082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G039082E2AtanPositive.lo = N3.frac (813806679907930184471630142621439626663221260874365715473622197028642571517305266842039533604348445109299156235717102503668389324526900514403130961526884491380191884193839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_94cedd0891adfbd4
  have hBridge10 : q11EdgeS003G039082E2AtanPositive.hi = N3.frac (162761335981913441398044973170518324475623732302205753069411713168632989238070318968690936335612291519851303462597102549310165064594896815075025548721468026317327887398493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_620858e844ad05c2
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (497126136970 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (813806679907930184471630142621439626663221260874365715473622197028642571517305266842039533604348445109299156235717102503668389324526900514403130961526884491380191884193839 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 916936589889670641706523473581254366569627001661172123051905259856314330312476386126941962467437621587327521960962887217340251813583397916715476512644619473192404400472064 rfl
  have hInt13 : (813806679907930184471630142621439626663221260874365715473622197028642571517305266842039533604348445109299156235717102503668389324526900514403130961526884491380191884193839 : Int) * 1099511627776 < ((497126136970 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 882988702257322895094552330783970289333676721044026283225864023296644005369268796059543649212498325176120850677293257785225560211677924472044088004731380526807595599527935 rfl
  have hBridge14 : (rdn q11EdgeS003G039082E2AtanPositive.lo) = N3.frac (497126136970) 1099511627776 := root129_rdn_cert (497126136970 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((497126136972 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (162761335981913441398044973170518324475623732302205753069411713168632989238070318968690936335612291519851303462597102549310165064594896815075025548721468026317327887398493 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 183387318373745694566716157874769499502986398026133274957663116287495977625261898802544309978627721144930761427625093013603369985284160429254328150883992188236276399341567 rfl
  have hInt17 : (162761335981913441398044973170518324475623732302205753069411713168632989238070318968690936335612291519851303462597102549310165064594896815075025548721468026317327887398493 : Int) * 1099511627776 ≤ (497126136972 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 176597740055653012793499002998275431677674346514906406297890740343095689511087137634752812357359468207758913100026135986909792419768104048497584752591207811763723600658432 rfl
  have hBridge18 : (rup q11EdgeS003G039082E2AtanPositive.hi) = N3.frac (497126136972) 1099511627776 := root129_rup_cert (497126136972 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G039082E2AtanValue.lo = N3.frac (248563068485) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G039082E2AtanValue.hi = N3.frac (124281534243) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (497126136970 : Int) * 549755813888 = (248563068485 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G039082E2AtanPositive.lo) = q11EdgeS003G039082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (497126136972 : Int) * 274877906944 = (124281534243 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G039082E2AtanPositive.hi) = q11EdgeS003G039082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G039082E2 : EV := ⟨⟨((-168505524209 : Rat) / 1099511627776), ((-5265797629 : Rat) / 34359738368)⟩, ⟨((-1148589733593 : Rat) / 2199023255552), ((-1148589732985 : Rat) / 2199023255552)⟩, ⟨((248563068485 : Rat) / 549755813888), ((124281534243 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G039082E2AtU_exact : edge q11EdgeS003G039082E2U q11EdgeS003G039082Y = q11EdgeS003G039082E2 := by
  refine q11Edge082_exact q11EdgeS003G039082E2U q11EdgeS003G039082Y q11EdgeS003G039082E2LogArgument q11EdgeS003G039082E2AtanArgument q11EdgeS003G039082E2LogValue q11EdgeS003G039082E2AtanValue q11EdgeS003G039082E2
    q11EdgeS003G039082E2LogArgument_exact q11EdgeS003G039082E2AtanArgument_exact q11EdgeS003G039082E2LogValue_exact q11EdgeS003G039082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082E2U = N3.frac (1374875475528562777241) (5305610884788130045000) := rfl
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
  have hInt18 : (0 : Int) * 5305610884788130045000 ≤ (1374875475528562777241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1374875475528562777241 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G039082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1061122176957626009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061122176957626008 rfl
  have hInt22 : (0 : Int) * 1061122176957626009 ≤ (566154403130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 566154403130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G039082E2LogValue.lo = N3.frac (-1148589733593) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G039082E2LogValue.hi = N3.frac (-1148589732985) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1148589733593 : Int) * (2199023255552 : Int) = (-1148589733593 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082E2LogValue.lo) = N3.frac (-1148589733593) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1148589732985 : Int) * (2199023255552 : Int) = (-1148589732985 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082E2LogValue.hi) = N3.frac (-1148589732985) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G039082E2AtanValue.lo = N3.frac (248563068485) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G039082E2AtanValue.hi = N3.frac (124281534243) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1148589733593 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3347612989145 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082E2LogValue.lo) - (1 : Rat)) = N3.frac (-3347612989145) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2333432344111784185064448851968000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1374875475528562777241 : Int) * (-3347612989145 : Int) * (2333432344111784185064448851968000 : Int) = (-920510200067265067509105357209789 : Int) * 5305610884788130045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082E2LogValue.lo) - (1 : Rat))) = N3.frac (-920510200067265067509105357209789) (2333432344111784185064448851968000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4557485047093328486454001664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (566154403130000000 : Int) * (248563068485 : Int) * (4557485047093328486454001664 : Int) = (1099414653736613190297265625 : Int) * 1061122176957626009 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G039082Y * q11EdgeS003G039082E2AtanValue.lo) = N3.frac (1099414653736613190297265625) (4557485047093328486454001664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2333432344111784185064448851968000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4557485047093328486454001664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2333432344111784185064448851968000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-920510200067265067509105357209789 : Int) * 4557485047093328486454001664 + (1099414653736613190297265625 : Int) * 2333432344111784185064448851968000) * (2333432344111784185064448851968000 : Int) = (-357609897354119114076905357209789 : Int) * 2333432344111784185064448851968000 * 4557485047093328486454001664 := rfl
  have hBridge57 : ((q11EdgeS003G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082E2AtanValue.lo)) = N3.frac (-357609897354119114076905357209789) (2333432344111784185064448851968000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1148589732985 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3347612988537 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082E2LogValue.hi) - (1 : Rat)) = N3.frac (-3347612988537) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11667161720558920925322244259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1374875475528562777241 : Int) * (-3347612988537 : Int) * (11667161720558920925322244259840000 : Int) = (-4602550999500401048424160617486417 : Int) * 5305610884788130045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082E2LogValue.hi) - (1 : Rat))) = N3.frac (-4602550999500401048424160617486417) (11667161720558920925322244259840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2278742523546664243227000832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (566154403130000000 : Int) * (124281534243 : Int) * (2278742523546664243227000832 : Int) = (549707326870518135785859375 : Int) * 1061122176957626009 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G039082Y * q11EdgeS003G039082E2AtanValue.hi) = N3.frac (549707326870518135785859375) (2278742523546664243227000832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11667161720558920925322244259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2278742523546664243227000832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11667161720558920925322244259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4602550999500401048424160617486417 : Int) * 2278742523546664243227000832 + (549707326870518135785859375 : Int) * 11667161720558920925322244259840000) * (11667161720558920925322244259840000 : Int) = (-1788049485923348193200560617486417 : Int) * 11667161720558920925322244259840000 * 2278742523546664243227000832 := rfl
  have hBridge77 : ((q11EdgeS003G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082E2AtanValue.hi)) = N3.frac (-1788049485923348193200560617486417) (11667161720558920925322244259840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2333432344111784185064448851968000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-168505524209 : Int) * 2333432344111784185064448851968000 ≤ (-357609897354119114076905357209789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2156085981267577296106240381812736 rfl
  have hInt80 : (-357609897354119114076905357209789 : Int) * 1099511627776 < ((-168505524209 : Int)+1) * 2333432344111784185064448851968000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177346362844206888958208470155263 rfl
  have hBridge81 : (rdn ((q11EdgeS003G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082E2AtanValue.lo))) = N3.frac (-168505524209) 1099511627776 := root129_rdn_cert (-168505524209 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11667161720558920925322244259840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-168505524128 : Int)-1) * 11667161720558920925322244259840000 < (-1788049485923348193200560617486417 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8965835078113497458650820439441407 rfl
  have hInt84 : (-1788049485923348193200560617486417 : Int) * 1099511627776 ≤ (-168505524128 : Int) * 11667161720558920925322244259840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2701326642445423466671423820398592 rfl
  have hBridge85 : (rup ((q11EdgeS003G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082E2AtanValue.hi))) = N3.frac (-168505524128) 1099511627776 := root129_rup_cert (-168505524128 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G039082E2.g.lo = N3.frac (-168505524209) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-168505524209 : Int) * 1099511627776 = (-168505524209 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082E2AtanValue.lo))) = q11EdgeS003G039082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G039082E2.g.hi = N3.frac (-5265797629) (34359738368) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-168505524128 : Int) * 34359738368 = (-5265797629 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082E2AtanValue.hi))) = q11EdgeS003G039082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G039082E2.l.lo = N3.frac (-1148589733593) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1148589733593 : Int) * 2199023255552 = (-1148589733593 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082E2LogValue.lo) = q11EdgeS003G039082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G039082E2.l.hi = N3.frac (-1148589732985) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1148589732985 : Int) * 2199023255552 = (-1148589732985 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082E2LogValue.hi) = q11EdgeS003G039082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G039082E2.a.lo = N3.frac (248563068485) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (248563068485 : Int) * 549755813888 = (248563068485 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G039082E2AtanValue.lo = q11EdgeS003G039082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G039082E2.a.hi = N3.frac (124281534243) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (124281534243 : Int) * 274877906944 = (124281534243 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G039082E2AtanValue.hi = q11EdgeS003G039082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G039082E2_exact : edge (q11EdgeS003G039082X - 2) q11EdgeS003G039082Y = q11EdgeS003G039082E2 := by
  rw [q11EdgeS003G039082E2U_exact]
  exact q11EdgeS003G039082E2AtU_exact

end Li2Lean.P0.Q11Data
end
