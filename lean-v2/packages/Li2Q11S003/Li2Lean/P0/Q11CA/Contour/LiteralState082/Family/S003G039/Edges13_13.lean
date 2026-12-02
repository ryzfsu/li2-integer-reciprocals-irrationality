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
def q11EdgeS003G039082F04U : Rat := ((35861346226651408069741 : Rat) / 5305610884788130045000)
def q11EdgeS003G039082F04LogArgument : Rat := ((1294049423392352347568131542768255695519807081 : Rat) / 28149506860782284146139968527831702025000000)
def q11EdgeS003G039082F04AtanArgument : Rat := ((35861346226651408069741 : Rat) / 2830772015650000000000)
theorem q11EdgeS003G039082F04U_exact : q11EdgeS003G039082X + frequencyEdge 4 = q11EdgeS003G039082F04U := by
  have hBridge1 : q11EdgeS003G039082X = N3.frac (11986097245104822867241) (5305610884788130045000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11986097245104822867241 : Int) * 2 + (9 : Int) * 5305610884788130045000) * (5305610884788130045000 : Int) = (35861346226651408069741 : Int) * 5305610884788130045000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G039082X + frequencyEdge 4) = N3.frac (35861346226651408069741) (5305610884788130045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G039082F04U = N3.frac (35861346226651408069741) (5305610884788130045000) := rfl
  have hInt9 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (35861346226651408069741 : Int) * 5305610884788130045000 = (35861346226651408069741 : Int) * 5305610884788130045000 := rfl
  have hBridge12 : (q11EdgeS003G039082X + frequencyEdge 4) = q11EdgeS003G039082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G039082F04LogArgument_exact : q11EdgeS003G039082F04U ^ 2 + q11EdgeS003G039082Y ^ 2 = q11EdgeS003G039082F04LogArgument := by
  have hBridge1 : q11EdgeS003G039082F04U = N3.frac (35861346226651408069741) (5305610884788130045000) := rfl
  have hInt2 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35861346226651408069741 : Int) * (35861346226651408069741 : Int) * (28149506860782284146139968527831702025000000 : Int) = (1286036153187765183723209042768255695519807081 : Int) * 5305610884788130045000 * 5305610884788130045000 := rfl
  have hBridge6 : (q11EdgeS003G039082F04U * q11EdgeS003G039082F04U) = N3.frac (1286036153187765183723209042768255695519807081) (28149506860782284146139968527831702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F04U ^ 2) = (q11EdgeS003G039082F04U * q11EdgeS003G039082F04U) := pow_two q11EdgeS003G039082F04U
  have hBridge8 : (q11EdgeS003G039082F04U ^ 2) = N3.frac (1286036153187765183723209042768255695519807081) (28149506860782284146139968527831702025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1286036153187765183723209042768255695519807081 : Int) * 1125980274431291365845598741113268081 + (320530808183486553796900000000000000 : Int) * 28149506860782284146139968527831702025000000) * (28149506860782284146139968527831702025000000 : Int) = (1294049423392352347568131542768255695519807081 : Int) * 28149506860782284146139968527831702025000000 * 1125980274431291365845598741113268081 := rfl
  have hBridge21 : ((q11EdgeS003G039082F04U ^ 2) + (q11EdgeS003G039082Y ^ 2)) = N3.frac (1294049423392352347568131542768255695519807081) (28149506860782284146139968527831702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G039082F04LogArgument = N3.frac (1294049423392352347568131542768255695519807081) (28149506860782284146139968527831702025000000) := rfl
  have hInt23 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1294049423392352347568131542768255695519807081 : Int) * 28149506860782284146139968527831702025000000 = (1294049423392352347568131542768255695519807081 : Int) * 28149506860782284146139968527831702025000000 := rfl
  have hBridge26 : ((q11EdgeS003G039082F04U ^ 2) + (q11EdgeS003G039082Y ^ 2)) = q11EdgeS003G039082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G039082F04AtanArgument_exact : q11EdgeS003G039082F04U / q11EdgeS003G039082Y = q11EdgeS003G039082F04AtanArgument := by
  have hBridge1 : q11EdgeS003G039082F04U = N3.frac (35861346226651408069741) (5305610884788130045000) := rfl
  have hBridge2 : q11EdgeS003G039082Y = N3.frac (566154403130000000) (1061122176957626009) := rfl
  have hInt3 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (566154403130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (35861346226651408069741 : Int) * 1061122176957626009 * (2830772015650000000000 : Int) = (35861346226651408069741 : Int) * 5305610884788130045000 * (566154403130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G039082F04U / q11EdgeS003G039082Y) = N3.frac (35861346226651408069741) (2830772015650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G039082F04AtanArgument = N3.frac (35861346226651408069741) (2830772015650000000000) := rfl
  have hInt10 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (35861346226651408069741 : Int) * 2830772015650000000000 = (35861346226651408069741 : Int) * 2830772015650000000000 := rfl
  have hBridge13 : (q11EdgeS003G039082F04U / q11EdgeS003G039082Y) = q11EdgeS003G039082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G039082F04LogK : Int := 6
def q11EdgeS003G039082F04LogDown : Rat := ((394884356615 : Rat) / 549755813888)
def q11EdgeS003G039082F04LogUp : Rat := ((789768713231 : Rat) / 1099511627776)
def q11EdgeS003G039082F04LogY : Rat := ((-154871457273 : Rat) / 944640170503)
theorem q11EdgeS003G039082F04LogK_exact : logRed q11EdgeS003G039082F04LogArgument = q11EdgeS003G039082F04LogK := by
  have hBridge1 : q11EdgeS003G039082F04LogArgument = N3.frac (1294049423392352347568131542768255695519807081) (28149506860782284146139968527831702025000000) := rfl
  have hInt2 : (28149506860782284146139968527831702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7831332857886482495371736123765810442567321 : Int) * 1294049423392352347568131542768255695519807081 + (-360010987732804446574061147725353491411192411 : Int) * 28149506860782284146139968527831702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G039082F04LogArgument.num = (1294049423392352347568131542768255695519807081 : Int) ∧ q11EdgeS003G039082F04LogArgument.den = (28149506860782284146139968527831702025000000 : Nat) := N3.canonical hInt2 (7831332857886482495371736123765810442567321) (-360010987732804446574061147725353491411192411) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1294049423392352347568131542768255695519807081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1294049423392352347568131542768255695519807081 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1294049423392352347568131542768255695519807081 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 28149506860782284146139968527831702025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (28149506860782284146139968527831702025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 28149506860782284146139968527831702025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (900784219545033092676478992890614464800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1294049423392352347568131542768255695519807081 : Int) * 1 * (900784219545033092676478992890614464800000000 : Int) = (1294049423392352347568131542768255695519807081 : Int) * 28149506860782284146139968527831702025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G039082F04LogArgument / pow2z (5 : Int)) = N3.frac (1294049423392352347568131542768255695519807081) (900784219545033092676478992890614464800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (900784219545033092676478992890614464800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 900784219545033092676478992890614464799999999 rfl
  have hInt41 : (4 : Int) * 900784219545033092676478992890614464800000000 < (1294049423392352347568131542768255695519807081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 279011391996924671998478656742309227359421242 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G039082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G039082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G039082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1294049423392352347568131542768255695519807081 : Int) - (Nat.log2 28149506860782284146139968527831702025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G039082F04LogArgument (5) he hBridge42
theorem q11EdgeS003G039082F04LogDown_exact : rdn (q11EdgeS003G039082F04LogArgument / pow2z q11EdgeS003G039082F04LogK) = q11EdgeS003G039082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G039082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G039082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G039082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F04LogArgument = N3.frac (1294049423392352347568131542768255695519807081) (28149506860782284146139968527831702025000000) := rfl
  have hInt10 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1801568439090066185352957985781228929600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1294049423392352347568131542768255695519807081 : Int) * 1 * (1801568439090066185352957985781228929600000000 : Int) = (1294049423392352347568131542768255695519807081 : Int) * 28149506860782284146139968527831702025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082F04LogArgument / pow2z q11EdgeS003G039082F04LogK) = N3.frac (1294049423392352347568131542768255695519807081) (1801568439090066185352957985781228929600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1801568439090066185352957985781228929600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (789768713230 : Int) * 1801568439090066185352957985781228929600000000 ≤ (1294049423392352347568131542768255695519807081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 778338302630925847321172902923855471801081856 rfl
  have hInt18 : (1294049423392352347568131542768255695519807081 : Int) * 1099511627776 < ((789768713230 : Int)+1) * 1801568439090066185352957985781228929600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1023230136459140338031785082857373457798918143 rfl
  have hBridge19 : (rdn (q11EdgeS003G039082F04LogArgument / pow2z q11EdgeS003G039082F04LogK)) = N3.frac (789768713230) 1099511627776 := root129_rdn_cert (789768713230 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G039082F04LogDown = N3.frac (394884356615) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (789768713230 : Int) * 549755813888 = (394884356615 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G039082F04LogArgument / pow2z q11EdgeS003G039082F04LogK)) = q11EdgeS003G039082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G039082F04LogUp_exact : rup (q11EdgeS003G039082F04LogArgument / pow2z q11EdgeS003G039082F04LogK) = q11EdgeS003G039082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G039082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G039082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G039082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F04LogArgument = N3.frac (1294049423392352347568131542768255695519807081) (28149506860782284146139968527831702025000000) := rfl
  have hInt10 : (28149506860782284146139968527831702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1801568439090066185352957985781228929600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1294049423392352347568131542768255695519807081 : Int) * 1 * (1801568439090066185352957985781228929600000000 : Int) = (1294049423392352347568131542768255695519807081 : Int) * 28149506860782284146139968527831702025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082F04LogArgument / pow2z q11EdgeS003G039082F04LogK) = N3.frac (1294049423392352347568131542768255695519807081) (1801568439090066185352957985781228929600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1801568439090066185352957985781228929600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((789768713231 : Int)-1) * 1801568439090066185352957985781228929600000000 < (1294049423392352347568131542768255695519807081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 778338302630925847321172902923855471801081855 rfl
  have hInt18 : (1294049423392352347568131542768255695519807081 : Int) * 1099511627776 ≤ (789768713231 : Int) * 1801568439090066185352957985781228929600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1023230136459140338031785082857373457798918144 rfl
  have hBridge19 : (rup (q11EdgeS003G039082F04LogArgument / pow2z q11EdgeS003G039082F04LogK)) = N3.frac (789768713231) 1099511627776 := root129_rup_cert (789768713231 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G039082F04LogUp = N3.frac (789768713231) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (789768713231 : Int) * 1099511627776 = (789768713231 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G039082F04LogArgument / pow2z q11EdgeS003G039082F04LogK)) = q11EdgeS003G039082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G039082F04LogY_exact : logCoordinate q11EdgeS003G039082F04LogDown = q11EdgeS003G039082F04LogY := by
  have hBridge1 : q11EdgeS003G039082F04LogDown = N3.frac (394884356615) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((394884356615 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-154871457273 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G039082F04LogDown - (1 : Rat)) = N3.frac (-154871457273) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((394884356615 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (944640170503 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G039082F04LogDown + (1 : Rat)) = N3.frac (944640170503) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (944640170503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (944640170503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-154871457273 : Int) * 549755813888 * (944640170503 : Int) = (-154871457273 : Int) * 549755813888 * (944640170503 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G039082F04LogDown - (1 : Rat)) / (q11EdgeS003G039082F04LogDown + (1 : Rat))) = N3.frac (-154871457273) (944640170503) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G039082F04LogDown = ((q11EdgeS003G039082F04LogDown - (1 : Rat)) / (q11EdgeS003G039082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G039082F04LogDown = N3.frac (-154871457273) (944640170503) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G039082F04LogY = N3.frac (-154871457273) (944640170503) := rfl
  have hInt23 : (944640170503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (944640170503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-154871457273 : Int) * 944640170503 = (-154871457273 : Int) * 944640170503 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G039082F04LogDown = q11EdgeS003G039082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G039082F04LogH0 : Rat := ((219817374500956972027741396774375291069474181663837679064207188314382281203528803185707521569685607348844303481988473787468 : Rat) / 217833579559685623141872923749330914286552685533677576169722075517420763494288713487770907493229598296549365287277517258865)
def q11EdgeS003G039082F04LogH1 : Rat := ((248127707709557032629464608148703495319596418942230004467915965963131797193569746206313044402900321 : Rat) / 732340855606940469260326352440705263058360727766733257147451235045298511013188869083547632816117955)
def q11EdgeS003G039082F04LogH2 : Rat := ((55785713451578472502493786058174233858627980997028694512066432446101125728 : Rat) / 273564153309244249164136719576773830473131412869863076300019178378100795665)
def q11EdgeS003G039082F04LogH3 : Rat := ((8946218573916363767888882793960682768270536823511 : Rat) / 61313536233436748950864831721496706455559757384237)
def q11EdgeS003G039082F04LogH4 : Rat := ((10031662083508070005371860 : Rat) / 88342160121065754216027891)
def q11EdgeS003G039082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G039082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G039082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G039082F04LogP1 : Rat := ((23985168277862664596529 : Rat) / 892345051727936911273009)
def q11EdgeS003G039082F04LogP2 : Rat := ((575288297317389459758460940427170542358847841 : Rat) / 796279691343334401959283528850606577344931914081)
def q11EdgeS003G039082F04LogP3 : Rat := ((13798386619442674717545966602035447710421932967056209533689567743889 : Rat) / 710556242361673374452303167731880079150990682778865133246803060722339729)
def q11EdgeS003G039082F04LogP4 : Rat := ((330956625030341092681126120684498484369260647495724096614693811862813297599771416990361281 : Rat) / 634061346845835904121494677437840054595983314083751737790001069303288754123973046825582366074561)
def q11EdgeS003G039082F04LogP5 : Rat := ((7938050344026225902065261847578919232701826682582041344789173230418973633547304500521315025370899466955808593649 : Rat) / 565801505349832787381488113634625751393643339048513184856420975369924061024126528539664694787609346224803546200720824049)
def q11EdgeS003G039082F04LogP6 : Rat := ((190395473299614644959507701063448041013713439802383526090630620267946526515645102323973549644827274150310762428513232261086165496844321 : Rat) / 504890173559141111695382324004236646965913126984874008439802944221395229511557536691425807227601314554584445124346524979452825475316164091793441)
theorem q11EdgeS003G039082F04LogH6_exact : hsum (q11EdgeS003G039082F04LogY ^ 2) 6 0 = q11EdgeS003G039082F04LogH6 := by
  have hBridge1 : q11EdgeS003G039082F04LogY = N3.frac (-154871457273) (944640170503) := rfl
  have hInt2 : (944640170503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (944640170503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (892345051727936911273009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154871457273 : Int) * (-154871457273 : Int) * (892345051727936911273009 : Int) = (23985168277862664596529 : Int) * 944640170503 * 944640170503 := rfl
  have hBridge6 : (q11EdgeS003G039082F04LogY * q11EdgeS003G039082F04LogY) = N3.frac (23985168277862664596529) (892345051727936911273009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F04LogY ^ 2) = (q11EdgeS003G039082F04LogY * q11EdgeS003G039082F04LogY) := pow_two q11EdgeS003G039082F04LogY
  have hBridge8 : (q11EdgeS003G039082F04LogY ^ 2) = N3.frac (23985168277862664596529) (892345051727936911273009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G039082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G039082F04LogH5_exact : hsum (q11EdgeS003G039082F04LogY ^ 2) 5 1 = q11EdgeS003G039082F04LogH5 := by
  have hBridge1 : q11EdgeS003G039082F04LogY = N3.frac (-154871457273) (944640170503) := rfl
  have hInt2 : (944640170503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (944640170503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (892345051727936911273009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154871457273 : Int) * (-154871457273 : Int) * (892345051727936911273009 : Int) = (23985168277862664596529 : Int) * 944640170503 * 944640170503 := rfl
  have hBridge6 : (q11EdgeS003G039082F04LogY * q11EdgeS003G039082F04LogY) = N3.frac (23985168277862664596529) (892345051727936911273009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F04LogY ^ 2) = (q11EdgeS003G039082F04LogY * q11EdgeS003G039082F04LogY) := pow_two q11EdgeS003G039082F04LogY
  have hBridge8 : (q11EdgeS003G039082F04LogY ^ 2) = N3.frac (23985168277862664596529) (892345051727936911273009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (892345051727936911273009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23985168277862664596529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 892345051727936911273009 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G039082F04LogY ^ 2) * q11EdgeS003G039082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G039082F04LogY ^ 2) * q11EdgeS003G039082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G039082F04LogY ^ 2) * q11EdgeS003G039082F04LogH6)) = q11EdgeS003G039082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082F04LogY ^ 2) 5 0 q11EdgeS003G039082F04LogH6 q11EdgeS003G039082F04LogH5 q11EdgeS003G039082F04LogH6_exact hBridge32
theorem q11EdgeS003G039082F04LogH4_exact : hsum (q11EdgeS003G039082F04LogY ^ 2) 4 2 = q11EdgeS003G039082F04LogH4 := by
  have hBridge1 : q11EdgeS003G039082F04LogY = N3.frac (-154871457273) (944640170503) := rfl
  have hInt2 : (944640170503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (944640170503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (892345051727936911273009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154871457273 : Int) * (-154871457273 : Int) * (892345051727936911273009 : Int) = (23985168277862664596529 : Int) * 944640170503 * 944640170503 := rfl
  have hBridge6 : (q11EdgeS003G039082F04LogY * q11EdgeS003G039082F04LogY) = N3.frac (23985168277862664596529) (892345051727936911273009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F04LogY ^ 2) = (q11EdgeS003G039082F04LogY * q11EdgeS003G039082F04LogY) := pow_two q11EdgeS003G039082F04LogY
  have hBridge8 : (q11EdgeS003G039082F04LogY ^ 2) = N3.frac (23985168277862664596529) (892345051727936911273009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F04LogH4 = N3.frac (10031662083508070005371860) (88342160121065754216027891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (892345051727936911273009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9815795569007306024003099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23985168277862664596529 : Int) * (1 : Int) * (9815795569007306024003099 : Int) = (23985168277862664596529 : Int) * 892345051727936911273009 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G039082F04LogY ^ 2) * q11EdgeS003G039082F04LogH5) = N3.frac (23985168277862664596529) (9815795569007306024003099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9815795569007306024003099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88342160121065754216027891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9815795569007306024003099 + (23985168277862664596529 : Int) * 9) * (88342160121065754216027891 : Int) = (10031662083508070005371860 : Int) * 9 * 9815795569007306024003099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G039082F04LogY ^ 2) * q11EdgeS003G039082F04LogH5)) = N3.frac (10031662083508070005371860) (88342160121065754216027891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88342160121065754216027891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88342160121065754216027891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10031662083508070005371860 : Int) * 88342160121065754216027891 = (10031662083508070005371860 : Int) * 88342160121065754216027891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G039082F04LogY ^ 2) * q11EdgeS003G039082F04LogH5)) = q11EdgeS003G039082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082F04LogY ^ 2) 4 1 q11EdgeS003G039082F04LogH5 q11EdgeS003G039082F04LogH4 q11EdgeS003G039082F04LogH5_exact hBridge32
theorem q11EdgeS003G039082F04LogH3_exact : hsum (q11EdgeS003G039082F04LogY ^ 2) 3 3 = q11EdgeS003G039082F04LogH3 := by
  have hBridge1 : q11EdgeS003G039082F04LogY = N3.frac (-154871457273) (944640170503) := rfl
  have hInt2 : (944640170503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (944640170503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (892345051727936911273009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154871457273 : Int) * (-154871457273 : Int) * (892345051727936911273009 : Int) = (23985168277862664596529 : Int) * 944640170503 * 944640170503 := rfl
  have hBridge6 : (q11EdgeS003G039082F04LogY * q11EdgeS003G039082F04LogY) = N3.frac (23985168277862664596529) (892345051727936911273009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F04LogY ^ 2) = (q11EdgeS003G039082F04LogY * q11EdgeS003G039082F04LogY) := pow_two q11EdgeS003G039082F04LogY
  have hBridge8 : (q11EdgeS003G039082F04LogY ^ 2) = N3.frac (23985168277862664596529) (892345051727936911273009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F04LogH3 = N3.frac (8946218573916363767888882793960682768270536823511) (61313536233436748950864831721496706455559757384237) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082F04LogH4 = N3.frac (10031662083508070005371860) (88342160121065754216027891) := rfl
  have hInt19 : (892345051727936911273009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88342160121065754216027891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8759076604776678421552118817356672350794251054891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23985168277862664596529 : Int) * (10031662083508070005371860 : Int) * (8759076604776678421552118817356672350794251054891 : Int) = (26734567019955049476680568086287202496612252660 : Int) * 892345051727936911273009 * 88342160121065754216027891 := rfl
  have hBridge23 : ((q11EdgeS003G039082F04LogY ^ 2) * q11EdgeS003G039082F04LogH4) = N3.frac (26734567019955049476680568086287202496612252660) (8759076604776678421552118817356672350794251054891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8759076604776678421552118817356672350794251054891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (61313536233436748950864831721496706455559757384237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8759076604776678421552118817356672350794251054891 + (26734567019955049476680568086287202496612252660 : Int) * 7) * (61313536233436748950864831721496706455559757384237 : Int) = (8946218573916363767888882793960682768270536823511 : Int) * 7 * 8759076604776678421552118817356672350794251054891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G039082F04LogY ^ 2) * q11EdgeS003G039082F04LogH4)) = N3.frac (8946218573916363767888882793960682768270536823511) (61313536233436748950864831721496706455559757384237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61313536233436748950864831721496706455559757384237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61313536233436748950864831721496706455559757384237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8946218573916363767888882793960682768270536823511 : Int) * 61313536233436748950864831721496706455559757384237 = (8946218573916363767888882793960682768270536823511 : Int) * 61313536233436748950864831721496706455559757384237 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G039082F04LogY ^ 2) * q11EdgeS003G039082F04LogH4)) = q11EdgeS003G039082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082F04LogY ^ 2) 3 2 q11EdgeS003G039082F04LogH4 q11EdgeS003G039082F04LogH3 q11EdgeS003G039082F04LogH4_exact hBridge32
theorem q11EdgeS003G039082F04LogH2_exact : hsum (q11EdgeS003G039082F04LogY ^ 2) 2 4 = q11EdgeS003G039082F04LogH2 := by
  have hBridge1 : q11EdgeS003G039082F04LogY = N3.frac (-154871457273) (944640170503) := rfl
  have hInt2 : (944640170503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (944640170503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (892345051727936911273009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154871457273 : Int) * (-154871457273 : Int) * (892345051727936911273009 : Int) = (23985168277862664596529 : Int) * 944640170503 * 944640170503 := rfl
  have hBridge6 : (q11EdgeS003G039082F04LogY * q11EdgeS003G039082F04LogY) = N3.frac (23985168277862664596529) (892345051727936911273009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F04LogY ^ 2) = (q11EdgeS003G039082F04LogY * q11EdgeS003G039082F04LogY) := pow_two q11EdgeS003G039082F04LogY
  have hBridge8 : (q11EdgeS003G039082F04LogY ^ 2) = N3.frac (23985168277862664596529) (892345051727936911273009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F04LogH2 = N3.frac (55785713451578472502493786058174233858627980997028694512066432446101125728) (273564153309244249164136719576773830473131412869863076300019178378100795665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082F04LogH3 = N3.frac (8946218573916363767888882793960682768270536823511) (61313536233436748950864831721496706455559757384237) := rfl
  have hInt19 : (892345051727936911273009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61313536233436748950864831721496706455559757384237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54712830661848849832827343915354766094626282573972615260003835675620159133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23985168277862664596529 : Int) * (8946218573916363767888882793960682768270536823511 : Int) * (54712830661848849832827343915354766094626282573972615260003835675620159133 : Int) = (214576557945924533933288428563893552800339684611215850412519354096193319 : Int) * 892345051727936911273009 * 61313536233436748950864831721496706455559757384237 := rfl
  have hBridge23 : ((q11EdgeS003G039082F04LogY ^ 2) * q11EdgeS003G039082F04LogH3) = N3.frac (214576557945924533933288428563893552800339684611215850412519354096193319) (54712830661848849832827343915354766094626282573972615260003835675620159133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54712830661848849832827343915354766094626282573972615260003835675620159133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (273564153309244249164136719576773830473131412869863076300019178378100795665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54712830661848849832827343915354766094626282573972615260003835675620159133 + (214576557945924533933288428563893552800339684611215850412519354096193319 : Int) * 5) * (273564153309244249164136719576773830473131412869863076300019178378100795665 : Int) = (55785713451578472502493786058174233858627980997028694512066432446101125728 : Int) * 5 * 54712830661848849832827343915354766094626282573972615260003835675620159133 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G039082F04LogY ^ 2) * q11EdgeS003G039082F04LogH3)) = N3.frac (55785713451578472502493786058174233858627980997028694512066432446101125728) (273564153309244249164136719576773830473131412869863076300019178378100795665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (273564153309244249164136719576773830473131412869863076300019178378100795665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (273564153309244249164136719576773830473131412869863076300019178378100795665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55785713451578472502493786058174233858627980997028694512066432446101125728 : Int) * 273564153309244249164136719576773830473131412869863076300019178378100795665 = (55785713451578472502493786058174233858627980997028694512066432446101125728 : Int) * 273564153309244249164136719576773830473131412869863076300019178378100795665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G039082F04LogY ^ 2) * q11EdgeS003G039082F04LogH3)) = q11EdgeS003G039082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082F04LogY ^ 2) 2 3 q11EdgeS003G039082F04LogH3 q11EdgeS003G039082F04LogH2 q11EdgeS003G039082F04LogH3_exact hBridge32
theorem q11EdgeS003G039082F04LogH1_exact : hsum (q11EdgeS003G039082F04LogY ^ 2) 1 5 = q11EdgeS003G039082F04LogH1 := by
  have hBridge1 : q11EdgeS003G039082F04LogY = N3.frac (-154871457273) (944640170503) := rfl
  have hInt2 : (944640170503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (944640170503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (892345051727936911273009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154871457273 : Int) * (-154871457273 : Int) * (892345051727936911273009 : Int) = (23985168277862664596529 : Int) * 944640170503 * 944640170503 := rfl
  have hBridge6 : (q11EdgeS003G039082F04LogY * q11EdgeS003G039082F04LogY) = N3.frac (23985168277862664596529) (892345051727936911273009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F04LogY ^ 2) = (q11EdgeS003G039082F04LogY * q11EdgeS003G039082F04LogY) := pow_two q11EdgeS003G039082F04LogY
  have hBridge8 : (q11EdgeS003G039082F04LogY ^ 2) = N3.frac (23985168277862664596529) (892345051727936911273009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F04LogH1 = N3.frac (248127707709557032629464608148703495319596418942230004467915965963131797193569746206313044402900321) (732340855606940469260326352440705263058360727766733257147451235045298511013188869083547632816117955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082F04LogH2 = N3.frac (55785713451578472502493786058174233858627980997028694512066432446101125728) (273564153309244249164136719576773830473131412869863076300019178378100795665) := rfl
  have hInt19 : (892345051727936911273009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (273564153309244249164136719576773830473131412869863076300019178378100795665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (244113618535646823086775450813568421019453575922244419049150411681766170337729623027849210938705985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23985168277862664596529 : Int) * (55785713451578472502493786058174233858627980997028694512066432446101125728 : Int) * (244113618535646823086775450813568421019453575922244419049150411681766170337729623027849210938705985 : Int) = (1338029724636736514229719111711691433380947673328528472921851427121875618613374392821277821398112 : Int) * 892345051727936911273009 * 273564153309244249164136719576773830473131412869863076300019178378100795665 := rfl
  have hBridge23 : ((q11EdgeS003G039082F04LogY ^ 2) * q11EdgeS003G039082F04LogH2) = N3.frac (1338029724636736514229719111711691433380947673328528472921851427121875618613374392821277821398112) (244113618535646823086775450813568421019453575922244419049150411681766170337729623027849210938705985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (244113618535646823086775450813568421019453575922244419049150411681766170337729623027849210938705985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (732340855606940469260326352440705263058360727766733257147451235045298511013188869083547632816117955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 244113618535646823086775450813568421019453575922244419049150411681766170337729623027849210938705985 + (1338029724636736514229719111711691433380947673328528472921851427121875618613374392821277821398112 : Int) * 3) * (732340855606940469260326352440705263058360727766733257147451235045298511013188869083547632816117955 : Int) = (248127707709557032629464608148703495319596418942230004467915965963131797193569746206313044402900321 : Int) * 3 * 244113618535646823086775450813568421019453575922244419049150411681766170337729623027849210938705985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G039082F04LogY ^ 2) * q11EdgeS003G039082F04LogH2)) = N3.frac (248127707709557032629464608148703495319596418942230004467915965963131797193569746206313044402900321) (732340855606940469260326352440705263058360727766733257147451235045298511013188869083547632816117955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (732340855606940469260326352440705263058360727766733257147451235045298511013188869083547632816117955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (732340855606940469260326352440705263058360727766733257147451235045298511013188869083547632816117955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (248127707709557032629464608148703495319596418942230004467915965963131797193569746206313044402900321 : Int) * 732340855606940469260326352440705263058360727766733257147451235045298511013188869083547632816117955 = (248127707709557032629464608148703495319596418942230004467915965963131797193569746206313044402900321 : Int) * 732340855606940469260326352440705263058360727766733257147451235045298511013188869083547632816117955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G039082F04LogY ^ 2) * q11EdgeS003G039082F04LogH2)) = q11EdgeS003G039082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082F04LogY ^ 2) 1 4 q11EdgeS003G039082F04LogH2 q11EdgeS003G039082F04LogH1 q11EdgeS003G039082F04LogH2_exact hBridge32
theorem q11EdgeS003G039082F04LogH0_exact : hsum (q11EdgeS003G039082F04LogY ^ 2) 0 6 = q11EdgeS003G039082F04LogH0 := by
  have hBridge1 : q11EdgeS003G039082F04LogY = N3.frac (-154871457273) (944640170503) := rfl
  have hInt2 : (944640170503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (944640170503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (892345051727936911273009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154871457273 : Int) * (-154871457273 : Int) * (892345051727936911273009 : Int) = (23985168277862664596529 : Int) * 944640170503 * 944640170503 := rfl
  have hBridge6 : (q11EdgeS003G039082F04LogY * q11EdgeS003G039082F04LogY) = N3.frac (23985168277862664596529) (892345051727936911273009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F04LogY ^ 2) = (q11EdgeS003G039082F04LogY * q11EdgeS003G039082F04LogY) := pow_two q11EdgeS003G039082F04LogY
  have hBridge8 : (q11EdgeS003G039082F04LogY ^ 2) = N3.frac (23985168277862664596529) (892345051727936911273009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082F04LogH0 = N3.frac (219817374500956972027741396774375291069474181663837679064207188314382281203528803185707521569685607348844303481988473787468) (217833579559685623141872923749330914286552685533677576169722075517420763494288713487770907493229598296549365287277517258865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082F04LogH1 = N3.frac (248127707709557032629464608148703495319596418942230004467915965963131797193569746206313044402900321) (732340855606940469260326352440705263058360727766733257147451235045298511013188869083547632816117955) := rfl
  have hInt19 : (892345051727936911273009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (732340855606940469260326352440705263058360727766733257147451235045298511013188869083547632816117955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (217833579559685623141872923749330914286552685533677576169722075517420763494288713487770907493229598296549365287277517258865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23985168277862664596529 : Int) * (248127707709557032629464608148703495319596418942230004467915965963131797193569746206313044402900321 : Int) * (217833579559685623141872923749330914286552685533677576169722075517420763494288713487770907493229598296549365287277517258865 : Int) = (1983794941271348885868473025044376782921496130160102894485112796961517709240089697936614076456009052294938194710956528603 : Int) * 892345051727936911273009 * 732340855606940469260326352440705263058360727766733257147451235045298511013188869083547632816117955 := rfl
  have hBridge23 : ((q11EdgeS003G039082F04LogY ^ 2) * q11EdgeS003G039082F04LogH1) = N3.frac (1983794941271348885868473025044376782921496130160102894485112796961517709240089697936614076456009052294938194710956528603) (217833579559685623141872923749330914286552685533677576169722075517420763494288713487770907493229598296549365287277517258865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (217833579559685623141872923749330914286552685533677576169722075517420763494288713487770907493229598296549365287277517258865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (217833579559685623141872923749330914286552685533677576169722075517420763494288713487770907493229598296549365287277517258865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 217833579559685623141872923749330914286552685533677576169722075517420763494288713487770907493229598296549365287277517258865 + (1983794941271348885868473025044376782921496130160102894485112796961517709240089697936614076456009052294938194710956528603 : Int) * 1) * (217833579559685623141872923749330914286552685533677576169722075517420763494288713487770907493229598296549365287277517258865 : Int) = (219817374500956972027741396774375291069474181663837679064207188314382281203528803185707521569685607348844303481988473787468 : Int) * 1 * 217833579559685623141872923749330914286552685533677576169722075517420763494288713487770907493229598296549365287277517258865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G039082F04LogY ^ 2) * q11EdgeS003G039082F04LogH1)) = N3.frac (219817374500956972027741396774375291069474181663837679064207188314382281203528803185707521569685607348844303481988473787468) (217833579559685623141872923749330914286552685533677576169722075517420763494288713487770907493229598296549365287277517258865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (217833579559685623141872923749330914286552685533677576169722075517420763494288713487770907493229598296549365287277517258865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (217833579559685623141872923749330914286552685533677576169722075517420763494288713487770907493229598296549365287277517258865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (219817374500956972027741396774375291069474181663837679064207188314382281203528803185707521569685607348844303481988473787468 : Int) * 217833579559685623141872923749330914286552685533677576169722075517420763494288713487770907493229598296549365287277517258865 = (219817374500956972027741396774375291069474181663837679064207188314382281203528803185707521569685607348844303481988473787468 : Int) * 217833579559685623141872923749330914286552685533677576169722075517420763494288713487770907493229598296549365287277517258865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G039082F04LogY ^ 2) * q11EdgeS003G039082F04LogH1)) = q11EdgeS003G039082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082F04LogY ^ 2) 0 5 q11EdgeS003G039082F04LogH1 q11EdgeS003G039082F04LogH0 q11EdgeS003G039082F04LogH1_exact hBridge32
theorem q11EdgeS003G039082F04LogP0_exact : (q11EdgeS003G039082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G039082F04LogP0 := by
  have hBridge1 : q11EdgeS003G039082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G039082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G039082F04LogP1_exact : (q11EdgeS003G039082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G039082F04LogP1 := by
  have hBridge1 : q11EdgeS003G039082F04LogP1 = N3.frac (23985168277862664596529) (892345051727936911273009) := rfl
  have hBridge2 : q11EdgeS003G039082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G039082F04LogY = N3.frac (-154871457273) (944640170503) := rfl
  have hInt4 : (944640170503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (944640170503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (892345051727936911273009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-154871457273 : Int) * (-154871457273 : Int) * (892345051727936911273009 : Int) = (23985168277862664596529 : Int) * 944640170503 * 944640170503 := rfl
  have hBridge8 : (q11EdgeS003G039082F04LogY * q11EdgeS003G039082F04LogY) = N3.frac (23985168277862664596529) (892345051727936911273009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F04LogY ^ 2) = (q11EdgeS003G039082F04LogY * q11EdgeS003G039082F04LogY) := pow_two q11EdgeS003G039082F04LogY
  have hBridge10 : (q11EdgeS003G039082F04LogY ^ 2) = N3.frac (23985168277862664596529) (892345051727936911273009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (892345051727936911273009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (892345051727936911273009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (23985168277862664596529 : Int) * (892345051727936911273009 : Int) = (23985168277862664596529 : Int) * 1 * 892345051727936911273009 := rfl
  have hBridge15 : (q11EdgeS003G039082F04LogP0 * (q11EdgeS003G039082F04LogY ^ 2)) = N3.frac (23985168277862664596529) (892345051727936911273009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (892345051727936911273009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (892345051727936911273009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23985168277862664596529 : Int) * 892345051727936911273009 = (23985168277862664596529 : Int) * 892345051727936911273009 := rfl
  have hBridge19 : (q11EdgeS003G039082F04LogP0 * (q11EdgeS003G039082F04LogY ^ 2)) = q11EdgeS003G039082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F04LogY ^ 2) 0 q11EdgeS003G039082F04LogP0 q11EdgeS003G039082F04LogP1 q11EdgeS003G039082F04LogP0_exact hBridge19
theorem q11EdgeS003G039082F04LogP2_exact : (q11EdgeS003G039082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G039082F04LogP2 := by
  have hBridge1 : q11EdgeS003G039082F04LogP2 = N3.frac (575288297317389459758460940427170542358847841) (796279691343334401959283528850606577344931914081) := rfl
  have hBridge2 : q11EdgeS003G039082F04LogP1 = N3.frac (23985168277862664596529) (892345051727936911273009) := rfl
  have hBridge3 : q11EdgeS003G039082F04LogY = N3.frac (-154871457273) (944640170503) := rfl
  have hInt4 : (944640170503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (944640170503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (892345051727936911273009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-154871457273 : Int) * (-154871457273 : Int) * (892345051727936911273009 : Int) = (23985168277862664596529 : Int) * 944640170503 * 944640170503 := rfl
  have hBridge8 : (q11EdgeS003G039082F04LogY * q11EdgeS003G039082F04LogY) = N3.frac (23985168277862664596529) (892345051727936911273009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F04LogY ^ 2) = (q11EdgeS003G039082F04LogY * q11EdgeS003G039082F04LogY) := pow_two q11EdgeS003G039082F04LogY
  have hBridge10 : (q11EdgeS003G039082F04LogY ^ 2) = N3.frac (23985168277862664596529) (892345051727936911273009) := hBridge9.trans hBridge8
  have hInt11 : (892345051727936911273009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (892345051727936911273009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (796279691343334401959283528850606577344931914081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23985168277862664596529 : Int) * (23985168277862664596529 : Int) * (796279691343334401959283528850606577344931914081 : Int) = (575288297317389459758460940427170542358847841 : Int) * 892345051727936911273009 * 892345051727936911273009 := rfl
  have hBridge15 : (q11EdgeS003G039082F04LogP1 * (q11EdgeS003G039082F04LogY ^ 2)) = N3.frac (575288297317389459758460940427170542358847841) (796279691343334401959283528850606577344931914081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (796279691343334401959283528850606577344931914081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (796279691343334401959283528850606577344931914081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (575288297317389459758460940427170542358847841 : Int) * 796279691343334401959283528850606577344931914081 = (575288297317389459758460940427170542358847841 : Int) * 796279691343334401959283528850606577344931914081 := rfl
  have hBridge19 : (q11EdgeS003G039082F04LogP1 * (q11EdgeS003G039082F04LogY ^ 2)) = q11EdgeS003G039082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F04LogY ^ 2) 1 q11EdgeS003G039082F04LogP1 q11EdgeS003G039082F04LogP2 q11EdgeS003G039082F04LogP1_exact hBridge19
theorem q11EdgeS003G039082F04LogP3_exact : (q11EdgeS003G039082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G039082F04LogP3 := by
  have hBridge1 : q11EdgeS003G039082F04LogP3 = N3.frac (13798386619442674717545966602035447710421932967056209533689567743889) (710556242361673374452303167731880079150990682778865133246803060722339729) := rfl
  have hBridge2 : q11EdgeS003G039082F04LogP2 = N3.frac (575288297317389459758460940427170542358847841) (796279691343334401959283528850606577344931914081) := rfl
  have hBridge3 : q11EdgeS003G039082F04LogY = N3.frac (-154871457273) (944640170503) := rfl
  have hInt4 : (944640170503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (944640170503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (892345051727936911273009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-154871457273 : Int) * (-154871457273 : Int) * (892345051727936911273009 : Int) = (23985168277862664596529 : Int) * 944640170503 * 944640170503 := rfl
  have hBridge8 : (q11EdgeS003G039082F04LogY * q11EdgeS003G039082F04LogY) = N3.frac (23985168277862664596529) (892345051727936911273009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F04LogY ^ 2) = (q11EdgeS003G039082F04LogY * q11EdgeS003G039082F04LogY) := pow_two q11EdgeS003G039082F04LogY
  have hBridge10 : (q11EdgeS003G039082F04LogY ^ 2) = N3.frac (23985168277862664596529) (892345051727936911273009) := hBridge9.trans hBridge8
  have hInt11 : (796279691343334401959283528850606577344931914081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (892345051727936911273009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (710556242361673374452303167731880079150990682778865133246803060722339729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (575288297317389459758460940427170542358847841 : Int) * (23985168277862664596529 : Int) * (710556242361673374452303167731880079150990682778865133246803060722339729 : Int) = (13798386619442674717545966602035447710421932967056209533689567743889 : Int) * 796279691343334401959283528850606577344931914081 * 892345051727936911273009 := rfl
  have hBridge15 : (q11EdgeS003G039082F04LogP2 * (q11EdgeS003G039082F04LogY ^ 2)) = N3.frac (13798386619442674717545966602035447710421932967056209533689567743889) (710556242361673374452303167731880079150990682778865133246803060722339729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (710556242361673374452303167731880079150990682778865133246803060722339729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (710556242361673374452303167731880079150990682778865133246803060722339729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13798386619442674717545966602035447710421932967056209533689567743889 : Int) * 710556242361673374452303167731880079150990682778865133246803060722339729 = (13798386619442674717545966602035447710421932967056209533689567743889 : Int) * 710556242361673374452303167731880079150990682778865133246803060722339729 := rfl
  have hBridge19 : (q11EdgeS003G039082F04LogP2 * (q11EdgeS003G039082F04LogY ^ 2)) = q11EdgeS003G039082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F04LogY ^ 2) 2 q11EdgeS003G039082F04LogP2 q11EdgeS003G039082F04LogP3 q11EdgeS003G039082F04LogP2_exact hBridge19
theorem q11EdgeS003G039082F04LogP4_exact : (q11EdgeS003G039082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G039082F04LogP4 := by
  have hBridge1 : q11EdgeS003G039082F04LogP4 = N3.frac (330956625030341092681126120684498484369260647495724096614693811862813297599771416990361281) (634061346845835904121494677437840054595983314083751737790001069303288754123973046825582366074561) := rfl
  have hBridge2 : q11EdgeS003G039082F04LogP3 = N3.frac (13798386619442674717545966602035447710421932967056209533689567743889) (710556242361673374452303167731880079150990682778865133246803060722339729) := rfl
  have hBridge3 : q11EdgeS003G039082F04LogY = N3.frac (-154871457273) (944640170503) := rfl
  have hInt4 : (944640170503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (944640170503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (892345051727936911273009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-154871457273 : Int) * (-154871457273 : Int) * (892345051727936911273009 : Int) = (23985168277862664596529 : Int) * 944640170503 * 944640170503 := rfl
  have hBridge8 : (q11EdgeS003G039082F04LogY * q11EdgeS003G039082F04LogY) = N3.frac (23985168277862664596529) (892345051727936911273009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F04LogY ^ 2) = (q11EdgeS003G039082F04LogY * q11EdgeS003G039082F04LogY) := pow_two q11EdgeS003G039082F04LogY
  have hBridge10 : (q11EdgeS003G039082F04LogY ^ 2) = N3.frac (23985168277862664596529) (892345051727936911273009) := hBridge9.trans hBridge8
  have hInt11 : (710556242361673374452303167731880079150990682778865133246803060722339729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (892345051727936911273009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (634061346845835904121494677437840054595983314083751737790001069303288754123973046825582366074561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13798386619442674717545966602035447710421932967056209533689567743889 : Int) * (23985168277862664596529 : Int) * (634061346845835904121494677437840054595983314083751737790001069303288754123973046825582366074561 : Int) = (330956625030341092681126120684498484369260647495724096614693811862813297599771416990361281 : Int) * 710556242361673374452303167731880079150990682778865133246803060722339729 * 892345051727936911273009 := rfl
  have hBridge15 : (q11EdgeS003G039082F04LogP3 * (q11EdgeS003G039082F04LogY ^ 2)) = N3.frac (330956625030341092681126120684498484369260647495724096614693811862813297599771416990361281) (634061346845835904121494677437840054595983314083751737790001069303288754123973046825582366074561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (634061346845835904121494677437840054595983314083751737790001069303288754123973046825582366074561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (634061346845835904121494677437840054595983314083751737790001069303288754123973046825582366074561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (330956625030341092681126120684498484369260647495724096614693811862813297599771416990361281 : Int) * 634061346845835904121494677437840054595983314083751737790001069303288754123973046825582366074561 = (330956625030341092681126120684498484369260647495724096614693811862813297599771416990361281 : Int) * 634061346845835904121494677437840054595983314083751737790001069303288754123973046825582366074561 := rfl
  have hBridge19 : (q11EdgeS003G039082F04LogP3 * (q11EdgeS003G039082F04LogY ^ 2)) = q11EdgeS003G039082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F04LogY ^ 2) 3 q11EdgeS003G039082F04LogP3 q11EdgeS003G039082F04LogP4 q11EdgeS003G039082F04LogP3_exact hBridge19
theorem q11EdgeS003G039082F04LogP5_exact : (q11EdgeS003G039082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G039082F04LogP5 := by
  have hBridge1 : q11EdgeS003G039082F04LogP5 = N3.frac (7938050344026225902065261847578919232701826682582041344789173230418973633547304500521315025370899466955808593649) (565801505349832787381488113634625751393643339048513184856420975369924061024126528539664694787609346224803546200720824049) := rfl
  have hBridge2 : q11EdgeS003G039082F04LogP4 = N3.frac (330956625030341092681126120684498484369260647495724096614693811862813297599771416990361281) (634061346845835904121494677437840054595983314083751737790001069303288754123973046825582366074561) := rfl
  have hBridge3 : q11EdgeS003G039082F04LogY = N3.frac (-154871457273) (944640170503) := rfl
  have hInt4 : (944640170503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (944640170503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (892345051727936911273009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-154871457273 : Int) * (-154871457273 : Int) * (892345051727936911273009 : Int) = (23985168277862664596529 : Int) * 944640170503 * 944640170503 := rfl
  have hBridge8 : (q11EdgeS003G039082F04LogY * q11EdgeS003G039082F04LogY) = N3.frac (23985168277862664596529) (892345051727936911273009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F04LogY ^ 2) = (q11EdgeS003G039082F04LogY * q11EdgeS003G039082F04LogY) := pow_two q11EdgeS003G039082F04LogY
  have hBridge10 : (q11EdgeS003G039082F04LogY ^ 2) = N3.frac (23985168277862664596529) (892345051727936911273009) := hBridge9.trans hBridge8
  have hInt11 : (634061346845835904121494677437840054595983314083751737790001069303288754123973046825582366074561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (892345051727936911273009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (565801505349832787381488113634625751393643339048513184856420975369924061024126528539664694787609346224803546200720824049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (330956625030341092681126120684498484369260647495724096614693811862813297599771416990361281 : Int) * (23985168277862664596529 : Int) * (565801505349832787381488113634625751393643339048513184856420975369924061024126528539664694787609346224803546200720824049 : Int) = (7938050344026225902065261847578919232701826682582041344789173230418973633547304500521315025370899466955808593649 : Int) * 634061346845835904121494677437840054595983314083751737790001069303288754123973046825582366074561 * 892345051727936911273009 := rfl
  have hBridge15 : (q11EdgeS003G039082F04LogP4 * (q11EdgeS003G039082F04LogY ^ 2)) = N3.frac (7938050344026225902065261847578919232701826682582041344789173230418973633547304500521315025370899466955808593649) (565801505349832787381488113634625751393643339048513184856420975369924061024126528539664694787609346224803546200720824049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (565801505349832787381488113634625751393643339048513184856420975369924061024126528539664694787609346224803546200720824049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (565801505349832787381488113634625751393643339048513184856420975369924061024126528539664694787609346224803546200720824049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7938050344026225902065261847578919232701826682582041344789173230418973633547304500521315025370899466955808593649 : Int) * 565801505349832787381488113634625751393643339048513184856420975369924061024126528539664694787609346224803546200720824049 = (7938050344026225902065261847578919232701826682582041344789173230418973633547304500521315025370899466955808593649 : Int) * 565801505349832787381488113634625751393643339048513184856420975369924061024126528539664694787609346224803546200720824049 := rfl
  have hBridge19 : (q11EdgeS003G039082F04LogP4 * (q11EdgeS003G039082F04LogY ^ 2)) = q11EdgeS003G039082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F04LogY ^ 2) 4 q11EdgeS003G039082F04LogP4 q11EdgeS003G039082F04LogP5 q11EdgeS003G039082F04LogP4_exact hBridge19
theorem q11EdgeS003G039082F04LogP6_exact : (q11EdgeS003G039082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G039082F04LogP6 := by
  have hBridge1 : q11EdgeS003G039082F04LogP6 = N3.frac (190395473299614644959507701063448041013713439802383526090630620267946526515645102323973549644827274150310762428513232261086165496844321) (504890173559141111695382324004236646965913126984874008439802944221395229511557536691425807227601314554584445124346524979452825475316164091793441) := rfl
  have hBridge2 : q11EdgeS003G039082F04LogP5 = N3.frac (7938050344026225902065261847578919232701826682582041344789173230418973633547304500521315025370899466955808593649) (565801505349832787381488113634625751393643339048513184856420975369924061024126528539664694787609346224803546200720824049) := rfl
  have hBridge3 : q11EdgeS003G039082F04LogY = N3.frac (-154871457273) (944640170503) := rfl
  have hInt4 : (944640170503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (944640170503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (892345051727936911273009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-154871457273 : Int) * (-154871457273 : Int) * (892345051727936911273009 : Int) = (23985168277862664596529 : Int) * 944640170503 * 944640170503 := rfl
  have hBridge8 : (q11EdgeS003G039082F04LogY * q11EdgeS003G039082F04LogY) = N3.frac (23985168277862664596529) (892345051727936911273009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F04LogY ^ 2) = (q11EdgeS003G039082F04LogY * q11EdgeS003G039082F04LogY) := pow_two q11EdgeS003G039082F04LogY
  have hBridge10 : (q11EdgeS003G039082F04LogY ^ 2) = N3.frac (23985168277862664596529) (892345051727936911273009) := hBridge9.trans hBridge8
  have hInt11 : (565801505349832787381488113634625751393643339048513184856420975369924061024126528539664694787609346224803546200720824049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (892345051727936911273009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (504890173559141111695382324004236646965913126984874008439802944221395229511557536691425807227601314554584445124346524979452825475316164091793441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7938050344026225902065261847578919232701826682582041344789173230418973633547304500521315025370899466955808593649 : Int) * (23985168277862664596529 : Int) * (504890173559141111695382324004236646965913126984874008439802944221395229511557536691425807227601314554584445124346524979452825475316164091793441 : Int) = (190395473299614644959507701063448041013713439802383526090630620267946526515645102323973549644827274150310762428513232261086165496844321 : Int) * 565801505349832787381488113634625751393643339048513184856420975369924061024126528539664694787609346224803546200720824049 * 892345051727936911273009 := rfl
  have hBridge15 : (q11EdgeS003G039082F04LogP5 * (q11EdgeS003G039082F04LogY ^ 2)) = N3.frac (190395473299614644959507701063448041013713439802383526090630620267946526515645102323973549644827274150310762428513232261086165496844321) (504890173559141111695382324004236646965913126984874008439802944221395229511557536691425807227601314554584445124346524979452825475316164091793441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (504890173559141111695382324004236646965913126984874008439802944221395229511557536691425807227601314554584445124346524979452825475316164091793441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (504890173559141111695382324004236646965913126984874008439802944221395229511557536691425807227601314554584445124346524979452825475316164091793441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (190395473299614644959507701063448041013713439802383526090630620267946526515645102323973549644827274150310762428513232261086165496844321 : Int) * 504890173559141111695382324004236646965913126984874008439802944221395229511557536691425807227601314554584445124346524979452825475316164091793441 = (190395473299614644959507701063448041013713439802383526090630620267946526515645102323973549644827274150310762428513232261086165496844321 : Int) * 504890173559141111695382324004236646965913126984874008439802944221395229511557536691425807227601314554584445124346524979452825475316164091793441 := rfl
  have hBridge19 : (q11EdgeS003G039082F04LogP5 * (q11EdgeS003G039082F04LogY ^ 2)) = q11EdgeS003G039082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F04LogY ^ 2) 5 q11EdgeS003G039082F04LogP5 q11EdgeS003G039082F04LogP6 q11EdgeS003G039082F04LogP5_exact hBridge19
def q11EdgeS003G039082F04LogPositive : QI := ⟨((4208932525787 : Rat) / 1099511627776), ((4208932526069 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G039082F04LogPositive_exact : logPos q11EdgeS003G039082F04LogArgument q11EdgeS003G039082F04LogK = q11EdgeS003G039082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G039082F04LogArgument q11EdgeS003G039082F04LogK q11EdgeS003G039082F04LogDown q11EdgeS003G039082F04LogUp q11EdgeS003G039082F04LogY q11EdgeS003G039082F04LogH0 q11EdgeS003G039082F04LogP6 q11EdgeS003G039082F04LogPositive
    q11EdgeS003G039082F04LogDown_exact q11EdgeS003G039082F04LogUp_exact q11EdgeS003G039082F04LogY_exact q11EdgeS003G039082F04LogH0_exact q11EdgeS003G039082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082F04LogDown = N3.frac (394884356615) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G039082F04LogUp = N3.frac (789768713231) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G039082F04LogY = N3.frac (-154871457273) (944640170503) := rfl
  have hBridge7 : q11EdgeS003G039082F04LogH0 = N3.frac (219817374500956972027741396774375291069474181663837679064207188314382281203528803185707521569685607348844303481988473787468) (217833579559685623141872923749330914286552685533677576169722075517420763494288713487770907493229598296549365287277517258865) := rfl
  have hBridge8 : q11EdgeS003G039082F04LogP6 = N3.frac (190395473299614644959507701063448041013713439802383526090630620267946526515645102323973549644827274150310762428513232261086165496844321) (504890173559141111695382324004236646965913126984874008439802944221395229511557536691425807227601314554584445124346524979452825475316164091793441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (394884356615 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394884356614 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G039082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (944640170503 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 944640170502 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-154871457273 : Int) * 1 < (0 : Int) * 944640170503 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 154871457272 rfl
  have hBridge16 : q11EdgeS003G039082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G039082F04LogY) = N3.frac (154871457273) (944640170503) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-154871457273) (944640170503))
  have hInt18 : (944640170503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (217833579559685623141872923749330914286552685533677576169722075517420763494288713487770907493229598296549365287277517258865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (205774349736540242709816641249327072903818007462625727101594031082899391974037328375796425859807448052978590781530263480092758788259095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-154871457273 : Int) * (219817374500956972027741396774375291069474181663837679064207188314382281203528803185707521569685607348844303481988473787468 : Int) * (205774349736540242709816641249327072903818007462625727101594031082899391974037328375796425859807448052978590781530263480092758788259095 : Int) = (-34043437122887997391005807901236002912133009200127677162399850188650320354800582059400128711054290430569595352640223043254330844854764 : Int) * 944640170503 * 217833579559685623141872923749330914286552685533677576169722075517420763494288713487770907493229598296549365287277517258865 := rfl
  have hBridge22 : (q11EdgeS003G039082F04LogY * q11EdgeS003G039082F04LogH0) = N3.frac (-34043437122887997391005807901236002912133009200127677162399850188650320354800582059400128711054290430569595352640223043254330844854764) (205774349736540242709816641249327072903818007462625727101594031082899391974037328375796425859807448052978590781530263480092758788259095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (205774349736540242709816641249327072903818007462625727101594031082899391974037328375796425859807448052978590781530263480092758788259095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (205774349736540242709816641249327072903818007462625727101594031082899391974037328375796425859807448052978590781530263480092758788259095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-34043437122887997391005807901236002912133009200127677162399850188650320354800582059400128711054290430569595352640223043254330844854764 : Int) * (205774349736540242709816641249327072903818007462625727101594031082899391974037328375796425859807448052978590781530263480092758788259095 : Int) = (-68086874245775994782011615802472005824266018400255354324799700377300640709601164118800257422108580861139190705280446086508661689709528 : Int) * 1 * 205774349736540242709816641249327072903818007462625727101594031082899391974037328375796425859807448052978590781530263480092758788259095 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G039082F04LogY * q11EdgeS003G039082F04LogH0)) = N3.frac (-68086874245775994782011615802472005824266018400255354324799700377300640709601164118800257422108580861139190705280446086508661689709528) (205774349736540242709816641249327072903818007462625727101594031082899391974037328375796425859807448052978590781530263480092758788259095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (944640170503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (504890173559141111695382324004236646965913126984874008439802944221395229511557536691425807227601314554584445124346524979452825475316164091793441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (476939539636196322106162925945134495884241193904077273634548514241020188186348528869283153037655715508549585742574348393045865628647763265503682249297070823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (154871457273 : Int) * (190395473299614644959507701063448041013713439802383526090630620267946526515645102323973549644827274150310762428513232261086165496844321 : Int) * (476939539636196322106162925945134495884241193904077273634548514241020188186348528869283153037655715508549585742574348393045865628647763265503682249297070823 : Int) = (29486824408093881814211461740362249945910872599420697824504180832452768292716492030598982597401011514034910623119540767037931260315932076084196633 : Int) * 944640170503 * 504890173559141111695382324004236646965913126984874008439802944221395229511557536691425807227601314554584445124346524979452825475316164091793441 := rfl
  have hBridge32 : ((-q11EdgeS003G039082F04LogY) * q11EdgeS003G039082F04LogP6) = N3.frac (29486824408093881814211461740362249945910872599420697824504180832452768292716492030598982597401011514034910623119540767037931260315932076084196633) (476939539636196322106162925945134495884241193904077273634548514241020188186348528869283153037655715508549585742574348393045865628647763265503682249297070823) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (944640170503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (944640170503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (892345051727936911273009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-154871457273 : Int) * (-154871457273 : Int) * (892345051727936911273009 : Int) = (23985168277862664596529 : Int) * 944640170503 * 944640170503 := rfl
  have hBridge37 : (q11EdgeS003G039082F04LogY * q11EdgeS003G039082F04LogY) = N3.frac (23985168277862664596529) (892345051727936911273009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G039082F04LogY ^ 2) = (q11EdgeS003G039082F04LogY * q11EdgeS003G039082F04LogY) := pow_two q11EdgeS003G039082F04LogY
  have hBridge39 : (q11EdgeS003G039082F04LogY ^ 2) = N3.frac (23985168277862664596529) (892345051727936911273009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (892345051727936911273009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (892345051727936911273009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 892345051727936911273009 - (23985168277862664596529 : Int) * 1) * (892345051727936911273009 : Int) = (868359883450074246676480 : Int) * 1 * 892345051727936911273009 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G039082F04LogY ^ 2)) = N3.frac (868359883450074246676480) (892345051727936911273009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (476939539636196322106162925945134495884241193904077273634548514241020188186348528869283153037655715508549585742574348393045865628647763265503682249297070823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (892345051727936911273009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (464119974946069873837152888422782067149018226053133770822515779060814623695503976596291551217216423147583303755391033546886394816606666411908104674932162560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (868359883450074246676480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (29486824408093881814211461740362249945910872599420697824504180832452768292716492030598982597401011514034910623119540767037931260315932076084196633 : Int) * 892345051727936911273009 * (464119974946069873837152888422782067149018226053133770822515779060814623695503976596291551217216423147583303755391033546886394816606666411908104674932162560 : Int) = (29486824408093881814211461740362249945910872599420697824504180832452768292716492030598982597401011514034910623119540767037931260315932076084196633 : Int) * 476939539636196322106162925945134495884241193904077273634548514241020188186348528869283153037655715508549585742574348393045865628647763265503682249297070823 * (868359883450074246676480 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G039082F04LogY) * q11EdgeS003G039082F04LogP6) / ((1 : Rat) - (q11EdgeS003G039082F04LogY ^ 2))) = N3.frac (29486824408093881814211461740362249945910872599420697824504180832452768292716492030598982597401011514034910623119540767037931260315932076084196633) (464119974946069873837152888422782067149018226053133770822515779060814623695503976596291551217216423147583303755391033546886394816606666411908104674932162560) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (464119974946069873837152888422782067149018226053133770822515779060814623695503976596291551217216423147583303755391033546886394816606666411908104674932162560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (232059987473034936918576444211391033574509113026566885411257889530407311847751988298145775608608211573791651877695516773443197408303333205954052337466081280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (29486824408093881814211461740362249945910872599420697824504180832452768292716492030598982597401011514034910623119540767037931260315932076084196633 : Int) * (232059987473034936918576444211391033574509113026566885411257889530407311847751988298145775608608211573791651877695516773443197408303333205954052337466081280 : Int) = (29486824408093881814211461740362249945910872599420697824504180832452768292716492030598982597401011514034910623119540767037931260315932076084196633 : Int) * 1 * 464119974946069873837152888422782067149018226053133770822515779060814623695503976596291551217216423147583303755391033546886394816606666411908104674932162560 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G039082F04LogY) * q11EdgeS003G039082F04LogP6) / ((1 : Rat) - (q11EdgeS003G039082F04LogY ^ 2)))) = N3.frac (29486824408093881814211461740362249945910872599420697824504180832452768292716492030598982597401011514034910623119540767037931260315932076084196633) (232059987473034936918576444211391033574509113026566885411257889530407311847751988298145775608608211573791651877695516773443197408303333205954052337466081280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS003G039082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS003G039082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G039082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G039082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((789768713231 : Int) * 549755813888 - (394884356615 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G039082F04LogUp - q11EdgeS003G039082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (789768713230 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (394884356615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (789768713230 : Int) = (1 : Int) * 1099511627776 * (394884356615 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G039082F04LogUp - q11EdgeS003G039082F04LogDown) / q11EdgeS003G039082F04LogDown) = N3.frac (1) (789768713230) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (205774349736540242709816641249327072903818007462625727101594031082899391974037328375796425859807448052978590781530263480092758788259095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (232059987473034936918576444211391033574509113026566885411257889530407311847751988298145775608608211573791651877695516773443197408303333205954052337466081280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (72933138920096694460124025323580039123417149808349592557823908138128012295007767750845815191276866494620233447275733843082147756895333293299845020346482688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-68086874245775994782011615802472005824266018400255354324799700377300640709601164118800257422108580861139190705280446086508661689709528 : Int) * 232059987473034936918576444211391033574509113026566885411257889530407311847751988298145775608608211573791651877695516773443197408303333205954052337466081280 - (29486824408093881814211461740362249945910872599420697824504180832452768292716492030598982597401011514034910623119540767037931260315932076084196633 : Int) * 205774349736540242709816641249327072903818007462625727101594031082899391974037328375796425859807448052978590781530263480092758788259095) * (72933138920096694460124025323580039123417149808349592557823908138128012295007767750845815191276866494620233447275733843082147756895333293299845020346482688 : Int) = (-24132208247855820204927495684087642826158523090936064403296767377770557471584872706197499929679829092580027410397616965038065491109839983499988951859355473 : Int) * 205774349736540242709816641249327072903818007462625727101594031082899391974037328375796425859807448052978590781530263480092758788259095 * 232059987473034936918576444211391033574509113026566885411257889530407311847751988298145775608608211573791651877695516773443197408303333205954052337466081280 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G039082F04LogY * q11EdgeS003G039082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082F04LogY) * q11EdgeS003G039082F04LogP6) / ((1 : Rat) - (q11EdgeS003G039082F04LogY ^ 2))))) = N3.frac (-24132208247855820204927495684087642826158523090936064403296767377770557471584872706197499929679829092580027410397616965038065491109839983499988951859355473) (72933138920096694460124025323580039123417149808349592557823908138128012295007767750845815191276866494620233447275733843082147756895333293299845020346482688) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G039082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (72933138920096694460124025323580039123417149808349592557823908138128012295007767750845815191276866494620233447275733843082147756895333293299845020346482688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (34777230701492640714704525625028628884991240410017772940551714009346014163497814059660823436392243621168247913015238687077592733810106894159243116544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-24132208247855820204927495684087642826158523090936064403296767377770557471584872706197499929679829092580027410397616965038065491109839983499988951859355473 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 72933138920096694460124025323580039123417149808349592557823908138128012295007767750845815191276866494620233447275733843082147756895333293299845020346482688) * (34777230701492640714704525625028628884991240410017772940551714009346014163497814059660823436392243621168247913015238687077592733810106894159243116544000000000000000000000 : Int) = (133127302848460773747163572716636299933435680555150502781455199683544095981493256749851534530698537574648722072121365218544556579582379095586506484547914081999047515715963 : Int) * 72933138920096694460124025323580039123417149808349592557823908138128012295007767750845815191276866494620233447275733843082147756895333293299845020346482688 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G039082F04LogY * q11EdgeS003G039082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082F04LogY) * q11EdgeS003G039082F04LogP6) / ((1 : Rat) - (q11EdgeS003G039082F04LogY ^ 2))))) + ((q11EdgeS003G039082F04LogK : Rat) * L2.lo)) = N3.frac (133127302848460773747163572716636299933435680555150502781455199683544095981493256749851534530698537574648722072121365218544556579582379095586506484547914081999047515715963) (34777230701492640714704525625028628884991240410017772940551714009346014163497814059660823436392243621168247913015238687077592733810106894159243116544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (205774349736540242709816641249327072903818007462625727101594031082899391974037328375796425859807448052978590781530263480092758788259095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (232059987473034936918576444211391033574509113026566885411257889530407311847751988298145775608608211573791651877695516773443197408303333205954052337466081280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2552659862203384306104340886325301369319600243292235739523836784834480430325271871279603531694690327311708170654650684507875171491336665265494575712126894080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-68086874245775994782011615802472005824266018400255354324799700377300640709601164118800257422108580861139190705280446086508661689709528 : Int) * 232059987473034936918576444211391033574509113026566885411257889530407311847751988298145775608608211573791651877695516773443197408303333205954052337466081280 + (29486824408093881814211461740362249945910872599420697824504180832452768292716492030598982597401011514034910623119540767037931260315932076084196633 : Int) * 205774349736540242709816641249327072903818007462625727101594031082899391974037328375796425859807448052978590781530263480092758788259095) * (2552659862203384306104340886325301369319600243292235739523836784834480430325271871279603531694690327311708170654650684507875171491336665265494575712126894080 : Int) = (-844627288026243570194396949030415340627578809372723056928131506082877533191509642277149672865616401097478706055148560067702395314009911695549107641225115629 : Int) * 205774349736540242709816641249327072903818007462625727101594031082899391974037328375796425859807448052978590781530263480092758788259095 * 232059987473034936918576444211391033574509113026566885411257889530407311847751988298145775608608211573791651877695516773443197408303333205954052337466081280 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G039082F04LogY * q11EdgeS003G039082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082F04LogY) * q11EdgeS003G039082F04LogP6) / ((1 : Rat) - (q11EdgeS003G039082F04LogY ^ 2))))) = N3.frac (-844627288026243570194396949030415340627578809372723056928131506082877533191509642277149672865616401097478706055148560067702395314009911695549107641225115629) (2552659862203384306104340886325301369319600243292235739523836784834480430325271871279603531694690327311708170654650684507875171491336665265494575712126894080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2552659862203384306104340886325301369319600243292235739523836784834480430325271871279603531694690327311708170654650684507875171491336665265494575712126894080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (789768713230 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2552659862203384306104340886325301369319600243292235739523836784834480430325271871279603531694690327311708170654650684507875171491336665265494575712126894080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-844627288026243570194396949030415340627578809372723056928131506082877533191509642277149672865616401097478706055148560067702395314009911695549107641225115629 : Int) * 789768713230 + (1 : Int) * 2552659862203384306104340886325301369319600243292235739523836784834480430325271871279603531694690327311708170654650684507875171491336665265494575712126894080) * (2552659862203384306104340886325301369319600243292235739523836784834480430325271871279603531694690327311708170654650684507875171491336665265494575712126894080 : Int) = (-844627288023011408905348787901723903307085371712821594635695898530184258739505581556192323539144141634085566232539145035766982056935583755738403543215306733 : Int) * 2552659862203384306104340886325301369319600243292235739523836784834480430325271871279603531694690327311708170654650684507875171491336665265494575712126894080 * 789768713230 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G039082F04LogY * q11EdgeS003G039082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082F04LogY) * q11EdgeS003G039082F04LogP6) / ((1 : Rat) - (q11EdgeS003G039082F04LogY ^ 2))))) + ((q11EdgeS003G039082F04LogUp - q11EdgeS003G039082F04LogDown) / q11EdgeS003G039082F04LogDown)) = N3.frac (-844627288023011408905348787901723903307085371712821594635695898530184258739505581556192323539144141634085566232539145035766982056935583755738403543215306733) (2552659862203384306104340886325301369319600243292235739523836784834480430325271871279603531694690327311708170654650684507875171491336665265494575712126894080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G039082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2552659862203384306104340886325301369319600243292235739523836784834480430325271871279603531694690327311708170654650684507875171491336665265494575712126894080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (243440614910448485002931679375200402194938682870124410583861998065422099144484698417625764054745705348177735391106670809543149136670748259114701815808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-844627288023011408905348787901723903307085371712821594635695898530184258739505581556192323539144141634085566232539145035766982056935583755738403543215306733 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 2552659862203384306104340886325301369319600243292235739523836784834480430325271871279603531694690327311708170654650684507875171491336665265494575712126894080) * (243440614910448485002931679375200402194938682870124410583861998065422099144484698417625764054745705348177735391106670809543149136670748259114701815808000000000000000000000 : Int) = (931891120001399478795226559635061038987660087008830739976435688360936550746481619563197101938812636312974271965629279764411539683846360373608457989568910957796983223250339 : Int) * 2552659862203384306104340886325301369319600243292235739523836784834480430325271871279603531694690327311708170654650684507875171491336665265494575712126894080 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G039082F04LogY * q11EdgeS003G039082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082F04LogY) * q11EdgeS003G039082F04LogP6) / ((1 : Rat) - (q11EdgeS003G039082F04LogY ^ 2))))) + ((q11EdgeS003G039082F04LogUp - q11EdgeS003G039082F04LogDown) / q11EdgeS003G039082F04LogDown)) + ((q11EdgeS003G039082F04LogK : Rat) * L2.hi)) = N3.frac (931891120001399478795226559635061038987660087008830739976435688360936550746481619563197101938812636312974271965629279764411539683846360373608457989568910957796983223250339) (243440614910448485002931679375200402194938682870124410583861998065422099144484698417625764054745705348177735391106670809543149136670748259114701815808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (34777230701492640714704525625028628884991240410017772940551714009346014163497814059660823436392243621168247913015238687077592733810106894159243116544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4208932525787 : Int) * 34777230701492640714704525625028628884991240410017772940551714009346014163497814059660823436392243621168247913015238687077592733810106894159243116544000000000000000000000 ≤ (133127302848460773747163572716636299933435680555150502781455199683544095981493256749851534530698537574648722072121365218544556579582379095586506484547914081999047515715963 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29004684494434990249108698089978541085634093665634347423897136074100591415250083513170411745202648703761902647145283633660963612909433938724877444037474086427420197388288 rfl
  have hInt115 : (133127302848460773747163572716636299933435680555150502781455199683544095981493256749851534530698537574648722072121365218544556579582379095586506484547914081999047515715963 : Int) * 1099511627776 < ((4208932525787 : Int)+1) * 34777230701492640714704525625028628884991240410017772940551714009346014163497814059660823436392243621168247913015238687077592733810106894159243116544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5772546207057650465595827535050087799357146744383425516654577935245422748247730546490411691189594917406345265869955053416629120900672955434365672506525913572579802611711 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G039082F04LogY * q11EdgeS003G039082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082F04LogY) * q11EdgeS003G039082F04LogP6) / ((1 : Rat) - (q11EdgeS003G039082F04LogY ^ 2))))) + ((q11EdgeS003G039082F04LogK : Rat) * L2.lo))) = N3.frac (4208932525787) 1099511627776 := root129_rdn_cert (4208932525787 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (243440614910448485002931679375200402194938682870124410583861998065422099144484698417625764054745705348177735391106670809543149136670748259114701815808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4208932526069 : Int)-1) * 243440614910448485002931679375200402194938682870124410583861998065422099144484698417625764054745705348177735391106670809543149136670748259114701815808000000000000000000000 < (931891120001399478795226559635061038987660087008830739976435688360936550746481619563197101938812636312974271965629279764411539683846360373608457989568910957796983223250339 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157324738004702304770614734367099187543781989793525319705639446251710009724842137450291450676095476611288605478464575693066265239983836026873821248020262738143443433816063 rfl
  have hInt119 : (931891120001399478795226559635061038987660087008830739976435688360936550746481619563197101938812636312974271965629279764411539683846360373608457989568910957796983223250339 : Int) * 1099511627776 ≤ (4208932526069 : Int) * 243440614910448485002931679375200402194938682870124410583861998065422099144484698417625764054745705348177735391106670809543149136670748259114701815808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86115876905746180232316945008101214651156693076599090878222551813712089419642560967334313378650228736889129912642095116476883896686912232240880567787737261856556566183936 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G039082F04LogY * q11EdgeS003G039082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082F04LogY) * q11EdgeS003G039082F04LogP6) / ((1 : Rat) - (q11EdgeS003G039082F04LogY ^ 2))))) + ((q11EdgeS003G039082F04LogUp - q11EdgeS003G039082F04LogDown) / q11EdgeS003G039082F04LogDown)) + ((q11EdgeS003G039082F04LogK : Rat) * L2.hi))) = N3.frac (4208932526069) 1099511627776 := root129_rup_cert (4208932526069 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G039082F04LogPositive.lo = N3.frac (4208932525787) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G039082F04LogPositive.hi = N3.frac (4208932526069) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4208932525787 : Int) * 1099511627776 = (4208932525787 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G039082F04LogY * q11EdgeS003G039082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082F04LogY) * q11EdgeS003G039082F04LogP6) / ((1 : Rat) - (q11EdgeS003G039082F04LogY ^ 2))))) + ((q11EdgeS003G039082F04LogK : Rat) * L2.lo))) = q11EdgeS003G039082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4208932526069 : Int) * 1099511627776 = (4208932526069 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G039082F04LogY * q11EdgeS003G039082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082F04LogY) * q11EdgeS003G039082F04LogP6) / ((1 : Rat) - (q11EdgeS003G039082F04LogY ^ 2))))) + ((q11EdgeS003G039082F04LogUp - q11EdgeS003G039082F04LogDown) / q11EdgeS003G039082F04LogDown)) + ((q11EdgeS003G039082F04LogK : Rat) * L2.hi))) = q11EdgeS003G039082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G039082F04LogValue : QI := ⟨((4208932525787 : Rat) / 1099511627776), ((4208932526069 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G039082F04LogValue_exact : logI q11EdgeS003G039082F04LogArgument = q11EdgeS003G039082F04LogValue := by
  refine q11LogI082_exact q11EdgeS003G039082F04LogArgument q11EdgeS003G039082F04LogK q11EdgeS003G039082F04LogPositive q11EdgeS003G039082F04LogValue q11EdgeS003G039082F04LogK_exact q11EdgeS003G039082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082F04LogArgument = N3.frac (1294049423392352347568131542768255695519807081) (28149506860782284146139968527831702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (28149506860782284146139968527831702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28149506860782284146139968527831702024999999 rfl
  have hInt7 : (0 : Int) * 28149506860782284146139968527831702025000000 < (1294049423392352347568131542768255695519807081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1294049423392352347568131542768255695519807080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G039082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G039082F04LogPositive.lo = N3.frac (4208932525787) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G039082F04LogPositive.hi = N3.frac (4208932526069) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G039082F04LogValue.lo = N3.frac (4208932525787) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G039082F04LogValue.hi = N3.frac (4208932526069) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4208932525787 : Int) * 1099511627776 = (4208932525787 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G039082F04LogPositive.lo = q11EdgeS003G039082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4208932526069 : Int) * 1099511627776 = (4208932526069 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G039082F04LogPositive.hi = q11EdgeS003G039082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G039082F04AtanMagnitude : Rat := ((35861346226651408069741 : Rat) / 2830772015650000000000)
def q11EdgeS003G039082F04AtanReduced : Rat := ((2830772015650000000000 : Rat) / 35861346226651408069741)
def q11EdgeS003G039082F04AtanRatio : Rat := ((2830772015650000000000 : Rat) / 35861346226651408069741)
def q11EdgeS003G039082F04AtanDown : Rat := ((43395843635 : Rat) / 549755813888)
def q11EdgeS003G039082F04AtanUp : Rat := ((86791687271 : Rat) / 1099511627776)
def q11EdgeS003G039082F04AtanIndex : Nat := 0
theorem q11EdgeS003G039082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G039082F04AtanArgument = q11EdgeS003G039082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G039082F04AtanArgument = N3.frac (35861346226651408069741) (2830772015650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt5 : (0 : Int) * 2830772015650000000000 ≤ (35861346226651408069741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35861346226651408069741 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G039082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G039082F04AtanMagnitude = N3.frac (35861346226651408069741) (2830772015650000000000) := rfl
  have hInt8 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (35861346226651408069741 : Int) * 2830772015650000000000 = (35861346226651408069741 : Int) * 2830772015650000000000 := rfl
  have hBridge11 : q11EdgeS003G039082F04AtanArgument = q11EdgeS003G039082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G039082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G039082F04AtanMagnitude = q11EdgeS003G039082F04AtanReduced := by
  have hBridge1 : q11EdgeS003G039082F04AtanMagnitude = N3.frac (35861346226651408069741) (2830772015650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt5 : (1 : Int) * 2830772015650000000000 < (35861346226651408069741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33030574211001408069740 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G039082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2830772015650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35861346226651408069741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (35861346226651408069741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2830772015650000000000 * (35861346226651408069741 : Int) = (2830772015650000000000 : Int) * 1 * (35861346226651408069741 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G039082F04AtanMagnitude) = N3.frac (2830772015650000000000) (35861346226651408069741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G039082F04AtanReduced = N3.frac (2830772015650000000000) (35861346226651408069741) := rfl
  have hInt14 : (35861346226651408069741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (35861346226651408069741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2830772015650000000000 : Int) * 35861346226651408069741 = (2830772015650000000000 : Int) * 35861346226651408069741 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G039082F04AtanMagnitude) = q11EdgeS003G039082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G039082F04AtanIndex_exact : atIdx q11EdgeS003G039082F04AtanReduced = q11EdgeS003G039082F04AtanIndex := by
  have hBridge1 : q11EdgeS003G039082F04AtanReduced = N3.frac (2830772015650000000000) (35861346226651408069741) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (35861346226651408069741 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35861346226651408069740 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2830772015650000000000 : Int) * 8 < (1 : Int) * 35861346226651408069741 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13215170101451408069740 rfl
  have hBridge13 : q11EdgeS003G039082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G039082F04AtanIndex]
theorem q11EdgeS003G039082F04AtanRatio_exact : (q11EdgeS003G039082F04AtanReduced - (q11EdgeS003G039082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G039082F04AtanReduced * ((q11EdgeS003G039082F04AtanIndex : Rat) / 4)) = q11EdgeS003G039082F04AtanRatio := by
  have hBridge1 : q11EdgeS003G039082F04AtanReduced = N3.frac (2830772015650000000000) (35861346226651408069741) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G039082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G039082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G039082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G039082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (35861346226651408069741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35861346226651408069741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2830772015650000000000 : Int) * 1 - (0 : Int) * 35861346226651408069741) * (35861346226651408069741 : Int) = (2830772015650000000000 : Int) * 35861346226651408069741 * 1 := rfl
  have hBridge16 : (q11EdgeS003G039082F04AtanReduced - ((q11EdgeS003G039082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (2830772015650000000000) (35861346226651408069741) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (35861346226651408069741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2830772015650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 35861346226651408069741 * 1 := rfl
  have hBridge22 : (q11EdgeS003G039082F04AtanReduced * ((q11EdgeS003G039082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G039082F04AtanReduced * ((q11EdgeS003G039082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (35861346226651408069741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35861346226651408069741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2830772015650000000000 : Int) * 1 * (35861346226651408069741 : Int) = (2830772015650000000000 : Int) * 35861346226651408069741 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G039082F04AtanReduced - ((q11EdgeS003G039082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G039082F04AtanReduced * ((q11EdgeS003G039082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2830772015650000000000) (35861346226651408069741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G039082F04AtanRatio = N3.frac (2830772015650000000000) (35861346226651408069741) := rfl
  have hInt35 : (35861346226651408069741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (35861346226651408069741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2830772015650000000000 : Int) * 35861346226651408069741 = (2830772015650000000000 : Int) * 35861346226651408069741 := rfl
  have hBridge38 : ((q11EdgeS003G039082F04AtanReduced - ((q11EdgeS003G039082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G039082F04AtanReduced * ((q11EdgeS003G039082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G039082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G039082F04AtanDown_exact : rdn q11EdgeS003G039082F04AtanRatio = q11EdgeS003G039082F04AtanDown := by
  have hBridge1 : q11EdgeS003G039082F04AtanRatio = N3.frac (2830772015650000000000) (35861346226651408069741) := rfl
  have hInt2 : 0 < (35861346226651408069741 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (86791687270 : Int) * 35861346226651408069741 ≤ (2830772015650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5356498200284778102930 rfl
  have hInt4 : (2830772015650000000000 : Int) * 1099511627776 < ((86791687270 : Int)+1) * 35861346226651408069741 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30504848026366629966810 rfl
  have hBridge5 : (rdn q11EdgeS003G039082F04AtanRatio) = N3.frac (86791687270) 1099511627776 := root129_rdn_cert (86791687270 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G039082F04AtanDown = N3.frac (43395843635) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (86791687270 : Int) * 549755813888 = (43395843635 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G039082F04AtanRatio) = q11EdgeS003G039082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G039082F04AtanUp_exact : rup q11EdgeS003G039082F04AtanRatio = q11EdgeS003G039082F04AtanUp := by
  have hBridge1 : q11EdgeS003G039082F04AtanRatio = N3.frac (2830772015650000000000) (35861346226651408069741) := rfl
  have hInt2 : 0 < (35861346226651408069741 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((86791687271 : Int)-1) * 35861346226651408069741 < (2830772015650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5356498200284778102929 rfl
  have hInt4 : (2830772015650000000000 : Int) * 1099511627776 ≤ (86791687271 : Int) * 35861346226651408069741 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30504848026366629966811 rfl
  have hBridge5 : (rup q11EdgeS003G039082F04AtanRatio) = N3.frac (86791687271) 1099511627776 := root129_rup_cert (86791687271 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G039082F04AtanUp = N3.frac (86791687271) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (86791687271 : Int) * 1099511627776 = (86791687271 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G039082F04AtanRatio) = q11EdgeS003G039082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G039082F04AtanH0 : Rat := ((1743941620594703335279104325575851599360374270503919279849303770598632675246442356348000255819643149250499824510063765257 : Rat) / (693 * 2 ^ 390))
def q11EdgeS003G039082F04AtanH1 : Rat := ((1920220729581580693472603752925675989645043330007548461906217557881099346063710345394115073569311 : Rat) / (693 * 2 ^ 312))
def q11EdgeS003G039082F04AtanH2 : Rat := ((19046902186563764042694251877004729858347065366312252115637132607990844637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G039082F04AtanH3 : Rat := ((8999439328999576592604184073335979532725874680239 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G039082F04AtanH4 : Rat := ((3307597210737089900322959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G039082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G039082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G039082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G039082F04AtanP1 : Rat := ((1883199244793370013225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G039082F04AtanP2 : Rat := ((3546439395590319154864615981684636674900625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G039082F04AtanP3 : Rat := ((6678651991481144636340916253635736837061217331672728881810765625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G039082F04AtanP4 : Rat := ((12577232386595028238218436722586062406692237649477657950206791300395234085853625390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G039082F04AtanP5 : Rat := ((23685434532026471937258407808910520042256572469962758359190951422867670137161960244704866249074352041015625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G039082F04AtanP6 : Rat := ((44604392423315059248145962745296782180822207888231803709520604685873925145005635862531381086686359435680456814976372148681640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G039082F04AtanH6_exact : hsum (-q11EdgeS003G039082F04AtanDown ^ 2) 6 0 = q11EdgeS003G039082F04AtanH6 := by
  have hBridge1 : q11EdgeS003G039082F04AtanDown = N3.frac (43395843635) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43395843635 : Int) * (43395843635 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1883199244793370013225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G039082F04AtanDown * q11EdgeS003G039082F04AtanDown) = N3.frac (1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F04AtanDown ^ 2) = (q11EdgeS003G039082F04AtanDown * q11EdgeS003G039082F04AtanDown) := pow_two q11EdgeS003G039082F04AtanDown
  have hBridge8 : (q11EdgeS003G039082F04AtanDown ^ 2) = N3.frac (1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082F04AtanDown ^ 2)) = N3.frac (-1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G039082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G039082F04AtanH5_exact : hsum (-q11EdgeS003G039082F04AtanDown ^ 2) 5 1 = q11EdgeS003G039082F04AtanH5 := by
  have hBridge1 : q11EdgeS003G039082F04AtanDown = N3.frac (43395843635) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43395843635 : Int) * (43395843635 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1883199244793370013225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G039082F04AtanDown * q11EdgeS003G039082F04AtanDown) = N3.frac (1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F04AtanDown ^ 2) = (q11EdgeS003G039082F04AtanDown * q11EdgeS003G039082F04AtanDown) := pow_two q11EdgeS003G039082F04AtanDown
  have hBridge8 : (q11EdgeS003G039082F04AtanDown ^ 2) = N3.frac (1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082F04AtanDown ^ 2)) = N3.frac (-1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1883199244793370013225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G039082F04AtanDown ^ 2)) * q11EdgeS003G039082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G039082F04AtanDown ^ 2)) * q11EdgeS003G039082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G039082F04AtanDown ^ 2)) * q11EdgeS003G039082F04AtanH6)) = q11EdgeS003G039082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082F04AtanDown ^ 2) 5 0 q11EdgeS003G039082F04AtanH6 q11EdgeS003G039082F04AtanH5 q11EdgeS003G039082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2bc2f84302990f3f : q11EdgeS003G039082F04AtanH4 = N3.frac (3307597210737089900322959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G039082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F04AtanH4_exact : hsum (-q11EdgeS003G039082F04AtanDown ^ 2) 4 2 = q11EdgeS003G039082F04AtanH4 := by
  have hBridge1 : q11EdgeS003G039082F04AtanDown = N3.frac (43395843635) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43395843635 : Int) * (43395843635 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1883199244793370013225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G039082F04AtanDown * q11EdgeS003G039082F04AtanDown) = N3.frac (1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F04AtanDown ^ 2) = (q11EdgeS003G039082F04AtanDown * q11EdgeS003G039082F04AtanDown) := pow_two q11EdgeS003G039082F04AtanDown
  have hBridge8 : (q11EdgeS003G039082F04AtanDown ^ 2) = N3.frac (1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082F04AtanDown ^ 2)) = N3.frac (-1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082F04AtanH4 = N3.frac (3307597210737089900322959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2bc2f84302990f3f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1883199244793370013225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1883199244793370013225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G039082F04AtanDown ^ 2)) * q11EdgeS003G039082F04AtanH5) = N3.frac (-1883199244793370013225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1883199244793370013225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3307597210737089900322959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G039082F04AtanDown ^ 2)) * q11EdgeS003G039082F04AtanH5)) = N3.frac (3307597210737089900322959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3307597210737089900322959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3307597210737089900322959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G039082F04AtanDown ^ 2)) * q11EdgeS003G039082F04AtanH5)) = q11EdgeS003G039082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082F04AtanDown ^ 2) 4 1 q11EdgeS003G039082F04AtanH5 q11EdgeS003G039082F04AtanH4 q11EdgeS003G039082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8352bbcbee3d2f89 : q11EdgeS003G039082F04AtanH3 = N3.frac (8999439328999576592604184073335979532725874680239) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G039082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F04AtanH3_exact : hsum (-q11EdgeS003G039082F04AtanDown ^ 2) 3 3 = q11EdgeS003G039082F04AtanH3 := by
  have hBridge1 : q11EdgeS003G039082F04AtanDown = N3.frac (43395843635) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43395843635 : Int) * (43395843635 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1883199244793370013225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G039082F04AtanDown * q11EdgeS003G039082F04AtanDown) = N3.frac (1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F04AtanDown ^ 2) = (q11EdgeS003G039082F04AtanDown * q11EdgeS003G039082F04AtanDown) := pow_two q11EdgeS003G039082F04AtanDown
  have hBridge8 : (q11EdgeS003G039082F04AtanDown ^ 2) = N3.frac (1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082F04AtanDown ^ 2)) = N3.frac (-1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082F04AtanH3 = N3.frac (8999439328999576592604184073335979532725874680239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8352bbcbee3d2f89
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082F04AtanH4 = N3.frac (3307597210737089900322959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2bc2f84302990f3f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1883199244793370013225 : Int) * (3307597210737089900322959 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-6228864569340744825873689870860235913601132775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082F04AtanDown ^ 2)) * q11EdgeS003G039082F04AtanH4) = N3.frac (-6228864569340744825873689870860235913601132775) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-6228864569340744825873689870860235913601132775 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8999439328999576592604184073335979532725874680239 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G039082F04AtanDown ^ 2)) * q11EdgeS003G039082F04AtanH4)) = N3.frac (8999439328999576592604184073335979532725874680239) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8999439328999576592604184073335979532725874680239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8999439328999576592604184073335979532725874680239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G039082F04AtanDown ^ 2)) * q11EdgeS003G039082F04AtanH4)) = q11EdgeS003G039082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082F04AtanDown ^ 2) 3 2 q11EdgeS003G039082F04AtanH4 q11EdgeS003G039082F04AtanH3 q11EdgeS003G039082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6476faff7a6c5837 : q11EdgeS003G039082F04AtanH2 = N3.frac (19046902186563764042694251877004729858347065366312252115637132607990844637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G039082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F04AtanH2_exact : hsum (-q11EdgeS003G039082F04AtanDown ^ 2) 2 4 = q11EdgeS003G039082F04AtanH2 := by
  have hBridge1 : q11EdgeS003G039082F04AtanDown = N3.frac (43395843635) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43395843635 : Int) * (43395843635 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1883199244793370013225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G039082F04AtanDown * q11EdgeS003G039082F04AtanDown) = N3.frac (1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F04AtanDown ^ 2) = (q11EdgeS003G039082F04AtanDown * q11EdgeS003G039082F04AtanDown) := pow_two q11EdgeS003G039082F04AtanDown
  have hBridge8 : (q11EdgeS003G039082F04AtanDown ^ 2) = N3.frac (1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082F04AtanDown ^ 2)) = N3.frac (-1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082F04AtanH2 = N3.frac (19046902186563764042694251877004729858347065366312252115637132607990844637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6476faff7a6c5837
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082F04AtanH3 = N3.frac (8999439328999576592604184073335979532725874680239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8352bbcbee3d2f89
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1883199244793370013225 : Int) * (8999439328999576592604184073335979532725874680239 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-16947737347935755214978274645436939169481740908811883054676908076160775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082F04AtanDown ^ 2)) * q11EdgeS003G039082F04AtanH3) = N3.frac (-16947737347935755214978274645436939169481740908811883054676908076160775) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-16947737347935755214978274645436939169481740908811883054676908076160775 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19046902186563764042694251877004729858347065366312252115637132607990844637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G039082F04AtanDown ^ 2)) * q11EdgeS003G039082F04AtanH3)) = N3.frac (19046902186563764042694251877004729858347065366312252115637132607990844637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19046902186563764042694251877004729858347065366312252115637132607990844637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19046902186563764042694251877004729858347065366312252115637132607990844637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G039082F04AtanDown ^ 2)) * q11EdgeS003G039082F04AtanH3)) = q11EdgeS003G039082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082F04AtanDown ^ 2) 2 3 q11EdgeS003G039082F04AtanH3 q11EdgeS003G039082F04AtanH2 q11EdgeS003G039082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8e98cd251495e970 : q11EdgeS003G039082F04AtanH1 = N3.frac (1920220729581580693472603752925675989645043330007548461906217557881099346063710345394115073569311) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G039082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F04AtanH1_exact : hsum (-q11EdgeS003G039082F04AtanDown ^ 2) 1 5 = q11EdgeS003G039082F04AtanH1 := by
  have hBridge1 : q11EdgeS003G039082F04AtanDown = N3.frac (43395843635) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43395843635 : Int) * (43395843635 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1883199244793370013225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G039082F04AtanDown * q11EdgeS003G039082F04AtanDown) = N3.frac (1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F04AtanDown ^ 2) = (q11EdgeS003G039082F04AtanDown * q11EdgeS003G039082F04AtanDown) := pow_two q11EdgeS003G039082F04AtanDown
  have hBridge8 : (q11EdgeS003G039082F04AtanDown ^ 2) = N3.frac (1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082F04AtanDown ^ 2)) = N3.frac (-1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082F04AtanH1 = N3.frac (1920220729581580693472603752925675989645043330007548461906217557881099346063710345394115073569311) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8e98cd251495e970
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082F04AtanH2 = N3.frac (19046902186563764042694251877004729858347065366312252115637132607990844637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6476faff7a6c5837
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1883199244793370013225 : Int) * (19046902186563764042694251877004729858347065366312252115637132607990844637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-7173822362678013688529114750755801265990828837712435975683267927231734621164525915667122064865 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082F04AtanDown ^ 2)) * q11EdgeS003G039082F04AtanH2) = N3.frac (-7173822362678013688529114750755801265990828837712435975683267927231734621164525915667122064865) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-7173822362678013688529114750755801265990828837712435975683267927231734621164525915667122064865 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1920220729581580693472603752925675989645043330007548461906217557881099346063710345394115073569311 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G039082F04AtanDown ^ 2)) * q11EdgeS003G039082F04AtanH2)) = N3.frac (1920220729581580693472603752925675989645043330007548461906217557881099346063710345394115073569311) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1920220729581580693472603752925675989645043330007548461906217557881099346063710345394115073569311 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1920220729581580693472603752925675989645043330007548461906217557881099346063710345394115073569311 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G039082F04AtanDown ^ 2)) * q11EdgeS003G039082F04AtanH2)) = q11EdgeS003G039082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082F04AtanDown ^ 2) 1 4 q11EdgeS003G039082F04AtanH2 q11EdgeS003G039082F04AtanH1 q11EdgeS003G039082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1754b8d2ed93d52e : q11EdgeS003G039082F04AtanH0 = N3.frac (1743941620594703335279104325575851599360374270503919279849303770598632675246442356348000255819643149250499824510063765257) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G039082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F04AtanH0_exact : hsum (-q11EdgeS003G039082F04AtanDown ^ 2) 0 6 = q11EdgeS003G039082F04AtanH0 := by
  have hBridge1 : q11EdgeS003G039082F04AtanDown = N3.frac (43395843635) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43395843635 : Int) * (43395843635 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1883199244793370013225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G039082F04AtanDown * q11EdgeS003G039082F04AtanDown) = N3.frac (1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082F04AtanDown ^ 2) = (q11EdgeS003G039082F04AtanDown * q11EdgeS003G039082F04AtanDown) := pow_two q11EdgeS003G039082F04AtanDown
  have hBridge8 : (q11EdgeS003G039082F04AtanDown ^ 2) = N3.frac (1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082F04AtanDown ^ 2)) = N3.frac (-1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082F04AtanH0 = N3.frac (1743941620594703335279104325575851599360374270503919279849303770598632675246442356348000255819643149250499824510063765257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1754b8d2ed93d52e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082F04AtanH1 = N3.frac (1920220729581580693472603752925675989645043330007548461906217557881099346063710345394115073569311) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8e98cd251495e970
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1883199244793370013225 : Int) * (1920220729581580693472603752925675989645043330007548461906217557881099346063710345394115073569311 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-3616158227784606743895660945717960122522325619764210767538938466473576763001928689445281117012629250555740116024137975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082F04AtanDown ^ 2)) * q11EdgeS003G039082F04AtanH1) = N3.frac (-3616158227784606743895660945717960122522325619764210767538938466473576763001928689445281117012629250555740116024137975) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-3616158227784606743895660945717960122522325619764210767538938466473576763001928689445281117012629250555740116024137975 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1743941620594703335279104325575851599360374270503919279849303770598632675246442356348000255819643149250499824510063765257 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G039082F04AtanDown ^ 2)) * q11EdgeS003G039082F04AtanH1)) = N3.frac (1743941620594703335279104325575851599360374270503919279849303770598632675246442356348000255819643149250499824510063765257) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1743941620594703335279104325575851599360374270503919279849303770598632675246442356348000255819643149250499824510063765257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1743941620594703335279104325575851599360374270503919279849303770598632675246442356348000255819643149250499824510063765257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G039082F04AtanDown ^ 2)) * q11EdgeS003G039082F04AtanH1)) = q11EdgeS003G039082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082F04AtanDown ^ 2) 0 5 q11EdgeS003G039082F04AtanH1 q11EdgeS003G039082F04AtanH0 q11EdgeS003G039082F04AtanH1_exact hBridge33
theorem q11EdgeS003G039082F04AtanP0_exact : (q11EdgeS003G039082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G039082F04AtanP0 := by
  have hBridge1 : q11EdgeS003G039082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G039082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_23264275d05e4b9c : q11EdgeS003G039082F04AtanP1 = N3.frac (1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G039082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F04AtanP1_exact : (q11EdgeS003G039082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G039082F04AtanP1 := by
  have hBridge1 : q11EdgeS003G039082F04AtanP1 = N3.frac (1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_23264275d05e4b9c
  have hBridge2 : q11EdgeS003G039082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G039082F04AtanDown = N3.frac (43395843635) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43395843635 : Int) * (43395843635 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1883199244793370013225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G039082F04AtanDown * q11EdgeS003G039082F04AtanDown) = N3.frac (1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F04AtanDown ^ 2) = (q11EdgeS003G039082F04AtanDown * q11EdgeS003G039082F04AtanDown) := pow_two q11EdgeS003G039082F04AtanDown
  have hBridge10 : (q11EdgeS003G039082F04AtanDown ^ 2) = N3.frac (1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1883199244793370013225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1883199244793370013225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082F04AtanP0 * (q11EdgeS003G039082F04AtanDown ^ 2)) = N3.frac (1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1883199244793370013225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1883199244793370013225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082F04AtanP0 * (q11EdgeS003G039082F04AtanDown ^ 2)) = q11EdgeS003G039082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F04AtanDown ^ 2) 0 q11EdgeS003G039082F04AtanP0 q11EdgeS003G039082F04AtanP1 q11EdgeS003G039082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_562c7de4c3f87b05 : q11EdgeS003G039082F04AtanP2 = N3.frac (3546439395590319154864615981684636674900625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G039082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F04AtanP2_exact : (q11EdgeS003G039082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G039082F04AtanP2 := by
  have hBridge1 : q11EdgeS003G039082F04AtanP2 = N3.frac (3546439395590319154864615981684636674900625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_562c7de4c3f87b05
  have hBridge2 : q11EdgeS003G039082F04AtanP1 = N3.frac (1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_23264275d05e4b9c
  have hBridge3 : q11EdgeS003G039082F04AtanDown = N3.frac (43395843635) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43395843635 : Int) * (43395843635 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1883199244793370013225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G039082F04AtanDown * q11EdgeS003G039082F04AtanDown) = N3.frac (1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F04AtanDown ^ 2) = (q11EdgeS003G039082F04AtanDown * q11EdgeS003G039082F04AtanDown) := pow_two q11EdgeS003G039082F04AtanDown
  have hBridge10 : (q11EdgeS003G039082F04AtanDown ^ 2) = N3.frac (1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1883199244793370013225 : Int) * (1883199244793370013225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3546439395590319154864615981684636674900625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082F04AtanP1 * (q11EdgeS003G039082F04AtanDown ^ 2)) = N3.frac (3546439395590319154864615981684636674900625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3546439395590319154864615981684636674900625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3546439395590319154864615981684636674900625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082F04AtanP1 * (q11EdgeS003G039082F04AtanDown ^ 2)) = q11EdgeS003G039082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F04AtanDown ^ 2) 1 q11EdgeS003G039082F04AtanP1 q11EdgeS003G039082F04AtanP2 q11EdgeS003G039082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d9962232e0bffba6 : q11EdgeS003G039082F04AtanP3 = N3.frac (6678651991481144636340916253635736837061217331672728881810765625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G039082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F04AtanP3_exact : (q11EdgeS003G039082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G039082F04AtanP3 := by
  have hBridge1 : q11EdgeS003G039082F04AtanP3 = N3.frac (6678651991481144636340916253635736837061217331672728881810765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d9962232e0bffba6
  have hBridge2 : q11EdgeS003G039082F04AtanP2 = N3.frac (3546439395590319154864615981684636674900625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_562c7de4c3f87b05
  have hBridge3 : q11EdgeS003G039082F04AtanDown = N3.frac (43395843635) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43395843635 : Int) * (43395843635 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1883199244793370013225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G039082F04AtanDown * q11EdgeS003G039082F04AtanDown) = N3.frac (1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F04AtanDown ^ 2) = (q11EdgeS003G039082F04AtanDown * q11EdgeS003G039082F04AtanDown) := pow_two q11EdgeS003G039082F04AtanDown
  have hBridge10 : (q11EdgeS003G039082F04AtanDown ^ 2) = N3.frac (1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3546439395590319154864615981684636674900625 : Int) * (1883199244793370013225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (6678651991481144636340916253635736837061217331672728881810765625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082F04AtanP2 * (q11EdgeS003G039082F04AtanDown ^ 2)) = N3.frac (6678651991481144636340916253635736837061217331672728881810765625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6678651991481144636340916253635736837061217331672728881810765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (6678651991481144636340916253635736837061217331672728881810765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082F04AtanP2 * (q11EdgeS003G039082F04AtanDown ^ 2)) = q11EdgeS003G039082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F04AtanDown ^ 2) 2 q11EdgeS003G039082F04AtanP2 q11EdgeS003G039082F04AtanP3 q11EdgeS003G039082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a940d3730cabf7f0 : q11EdgeS003G039082F04AtanP4 = N3.frac (12577232386595028238218436722586062406692237649477657950206791300395234085853625390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G039082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F04AtanP4_exact : (q11EdgeS003G039082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G039082F04AtanP4 := by
  have hBridge1 : q11EdgeS003G039082F04AtanP4 = N3.frac (12577232386595028238218436722586062406692237649477657950206791300395234085853625390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a940d3730cabf7f0
  have hBridge2 : q11EdgeS003G039082F04AtanP3 = N3.frac (6678651991481144636340916253635736837061217331672728881810765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d9962232e0bffba6
  have hBridge3 : q11EdgeS003G039082F04AtanDown = N3.frac (43395843635) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43395843635 : Int) * (43395843635 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1883199244793370013225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G039082F04AtanDown * q11EdgeS003G039082F04AtanDown) = N3.frac (1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F04AtanDown ^ 2) = (q11EdgeS003G039082F04AtanDown * q11EdgeS003G039082F04AtanDown) := pow_two q11EdgeS003G039082F04AtanDown
  have hBridge10 : (q11EdgeS003G039082F04AtanDown ^ 2) = N3.frac (1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6678651991481144636340916253635736837061217331672728881810765625 : Int) * (1883199244793370013225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (12577232386595028238218436722586062406692237649477657950206791300395234085853625390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082F04AtanP3 * (q11EdgeS003G039082F04AtanDown ^ 2)) = N3.frac (12577232386595028238218436722586062406692237649477657950206791300395234085853625390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12577232386595028238218436722586062406692237649477657950206791300395234085853625390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (12577232386595028238218436722586062406692237649477657950206791300395234085853625390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082F04AtanP3 * (q11EdgeS003G039082F04AtanDown ^ 2)) = q11EdgeS003G039082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F04AtanDown ^ 2) 3 q11EdgeS003G039082F04AtanP3 q11EdgeS003G039082F04AtanP4 q11EdgeS003G039082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6db7d72fe41e0b23 : q11EdgeS003G039082F04AtanP5 = N3.frac (23685434532026471937258407808910520042256572469962758359190951422867670137161960244704866249074352041015625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G039082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F04AtanP5_exact : (q11EdgeS003G039082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G039082F04AtanP5 := by
  have hBridge1 : q11EdgeS003G039082F04AtanP5 = N3.frac (23685434532026471937258407808910520042256572469962758359190951422867670137161960244704866249074352041015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6db7d72fe41e0b23
  have hBridge2 : q11EdgeS003G039082F04AtanP4 = N3.frac (12577232386595028238218436722586062406692237649477657950206791300395234085853625390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a940d3730cabf7f0
  have hBridge3 : q11EdgeS003G039082F04AtanDown = N3.frac (43395843635) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43395843635 : Int) * (43395843635 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1883199244793370013225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G039082F04AtanDown * q11EdgeS003G039082F04AtanDown) = N3.frac (1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F04AtanDown ^ 2) = (q11EdgeS003G039082F04AtanDown * q11EdgeS003G039082F04AtanDown) := pow_two q11EdgeS003G039082F04AtanDown
  have hBridge10 : (q11EdgeS003G039082F04AtanDown ^ 2) = N3.frac (1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12577232386595028238218436722586062406692237649477657950206791300395234085853625390625 : Int) * (1883199244793370013225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (23685434532026471937258407808910520042256572469962758359190951422867670137161960244704866249074352041015625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082F04AtanP4 * (q11EdgeS003G039082F04AtanDown ^ 2)) = N3.frac (23685434532026471937258407808910520042256572469962758359190951422867670137161960244704866249074352041015625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23685434532026471937258407808910520042256572469962758359190951422867670137161960244704866249074352041015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (23685434532026471937258407808910520042256572469962758359190951422867670137161960244704866249074352041015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082F04AtanP4 * (q11EdgeS003G039082F04AtanDown ^ 2)) = q11EdgeS003G039082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F04AtanDown ^ 2) 4 q11EdgeS003G039082F04AtanP4 q11EdgeS003G039082F04AtanP5 q11EdgeS003G039082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5bc29721e21ee2d7 : q11EdgeS003G039082F04AtanP6 = N3.frac (44604392423315059248145962745296782180822207888231803709520604685873925145005635862531381086686359435680456814976372148681640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G039082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F04AtanP6_exact : (q11EdgeS003G039082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G039082F04AtanP6 := by
  have hBridge1 : q11EdgeS003G039082F04AtanP6 = N3.frac (44604392423315059248145962745296782180822207888231803709520604685873925145005635862531381086686359435680456814976372148681640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5bc29721e21ee2d7
  have hBridge2 : q11EdgeS003G039082F04AtanP5 = N3.frac (23685434532026471937258407808910520042256572469962758359190951422867670137161960244704866249074352041015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6db7d72fe41e0b23
  have hBridge3 : q11EdgeS003G039082F04AtanDown = N3.frac (43395843635) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43395843635 : Int) * (43395843635 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1883199244793370013225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G039082F04AtanDown * q11EdgeS003G039082F04AtanDown) = N3.frac (1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082F04AtanDown ^ 2) = (q11EdgeS003G039082F04AtanDown * q11EdgeS003G039082F04AtanDown) := pow_two q11EdgeS003G039082F04AtanDown
  have hBridge10 : (q11EdgeS003G039082F04AtanDown ^ 2) = N3.frac (1883199244793370013225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23685434532026471937258407808910520042256572469962758359190951422867670137161960244704866249074352041015625 : Int) * (1883199244793370013225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (44604392423315059248145962745296782180822207888231803709520604685873925145005635862531381086686359435680456814976372148681640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082F04AtanP5 * (q11EdgeS003G039082F04AtanDown ^ 2)) = N3.frac (44604392423315059248145962745296782180822207888231803709520604685873925145005635862531381086686359435680456814976372148681640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44604392423315059248145962745296782180822207888231803709520604685873925145005635862531381086686359435680456814976372148681640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (44604392423315059248145962745296782180822207888231803709520604685873925145005635862531381086686359435680456814976372148681640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082F04AtanP5 * (q11EdgeS003G039082F04AtanDown ^ 2)) = q11EdgeS003G039082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082F04AtanDown ^ 2) 5 q11EdgeS003G039082F04AtanP5 q11EdgeS003G039082F04AtanP6 q11EdgeS003G039082F04AtanP5_exact hBridge19
def q11EdgeS003G039082F04AtanSeries : QI := ⟨((297346679025185775556856263475696472801045751062469685277070173293496875049084144480044641064858268458367813805706277871376674768434094295083806197966837665 : Rat) / (9009 * 2 ^ 507)), ((297346679028621543406298775634524988639048986717531053423927219982579163752021005493666391247170937165213863369664334368854243225732884438777611713387292767 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS003G039082F04AtanShifted : QI := ⟨((297346679025185775556856263475696472801045751062469685277070173293496875049084144480044641064858268458367813805706277871376674768434094295083806197966837665 : Rat) / (9009 * 2 ^ 507)), ((297346679028621543406298775634524988639048986717531053423927219982579163752021005493666391247170937165213863369664334368854243225732884438777611713387292767 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS003G039082F04AtanPositive : QI := ⟨((537106018396116797510793799695874883302200871815590109386000161709366877338339101560033486496353170854127445610598188190475886910625317762893767730058491986630643792288721 : Rat) / (859165191650390625 * 2 ^ 507)), ((537106018396444457868108490933344725715764646332786961710938141668137204901009622633578533739497290600183984472014724679067258910859360016265570060506877155264215368524847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS003G039082F04AtanValue : QI := ⟨((1640496733813 : Rat) / 1099511627776), ((1640496733815 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_085db1c958582bf7 : q11EdgeS003G039082F04AtanSeries.lo = N3.frac (297346679025185775556856263475696472801045751062469685277070173293496875049084144480044641064858268458367813805706277871376674768434094295083806197966837665) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G039082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d299fa944702248b : q11EdgeS003G039082F04AtanSeries.hi = N3.frac (297346679028621543406298775634524988639048986717531053423927219982579163752021005493666391247170937165213863369664334368854243225732884438777611713387292767) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G039082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F04AtanSeries_exact : atser q11EdgeS003G039082F04AtanRatio = q11EdgeS003G039082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G039082F04AtanRatio q11EdgeS003G039082F04AtanDown q11EdgeS003G039082F04AtanUp q11EdgeS003G039082F04AtanH0 q11EdgeS003G039082F04AtanP6 q11EdgeS003G039082F04AtanSeries
    q11EdgeS003G039082F04AtanDown_exact q11EdgeS003G039082F04AtanUp_exact q11EdgeS003G039082F04AtanH0_exact q11EdgeS003G039082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082F04AtanDown = N3.frac (43395843635) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G039082F04AtanUp = N3.frac (86791687271) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G039082F04AtanH0 = N3.frac (1743941620594703335279104325575851599360374270503919279849303770598632675246442356348000255819643149250499824510063765257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1754b8d2ed93d52e
  have hBridge7 : q11EdgeS003G039082F04AtanP6 = N3.frac (44604392423315059248145962745296782180822207888231803709520604685873925145005635862531381086686359435680456814976372148681640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5bc29721e21ee2d7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (43395843635 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43395843635 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G039082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (43395843635 : Int) * (1743941620594703335279104325575851599360374270503919279849303770598632675246442356348000255819643149250499824510063765257 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (75679817875896241646984990395541787337807467857865273723002192792514173919796347586118768746489232866373657830033667640972117589195 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G039082F04AtanDown * q11EdgeS003G039082F04AtanH0) = N3.frac (75679817875896241646984990395541787337807467857865273723002192792514173919796347586118768746489232866373657830033667640972117589195) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (43395843635 : Int) * (44604392423315059248145962745296782180822207888231803709520604685873925145005635862531381086686359435680456814976372148681640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1935645239036359039473302862951434491187614829253170910412369121758833148916359275084160168918437634358195943768084771983757447957763671875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G039082F04AtanDown * q11EdgeS003G039082F04AtanP6) = N3.frac (1935645239036359039473302862951434491187614829253170910412369121758833148916359275084160168918437634358195943768084771983757447957763671875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1935645239036359039473302862951434491187614829253170910412369121758833148916359275084160168918437634358195943768084771983757447957763671875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1935645239036359039473302862951434491187614829253170910412369121758833148916359275084160168918437634358195943768084771983757447957763671875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G039082F04AtanDown * q11EdgeS003G039082F04AtanP6) / (13 : Rat)) = N3.frac (1935645239036359039473302862951434491187614829253170910412369121758833148916359275084160168918437634358195943768084771983757447957763671875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((75679817875896241646984990395541787337807467857865273723002192792514173919796347586118768746489232866373657830033667640972117589195 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1935645239036359039473302862951434491187614829253170910412369121758833148916359275084160168918437634358195943768084771983757447957763671875 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (297346679025185775556856263475696472801045751062469685277070173293496875049084144480044641064858268458367813805706277871376674768434094295083806197966837665 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G039082F04AtanDown * q11EdgeS003G039082F04AtanH0) - ((q11EdgeS003G039082F04AtanDown * q11EdgeS003G039082F04AtanP6) / (13 : Rat))) = N3.frac (297346679025185775556856263475696472801045751062469685277070173293496875049084144480044641064858268458367813805706277871376674768434094295083806197966837665) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((75679817875896241646984990395541787337807467857865273723002192792514173919796347586118768746489232866373657830033667640972117589195 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1935645239036359039473302862951434491187614829253170910412369121758833148916359275084160168918437634358195943768084771983757447957763671875 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (297346679025188458361157567869325182798813801750674471311223518188378706592686902222789039138813535104361934760267498330954737333928063782906675658416056415 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G039082F04AtanDown * q11EdgeS003G039082F04AtanH0) + ((q11EdgeS003G039082F04AtanDown * q11EdgeS003G039082F04AtanP6) / (13 : Rat))) = N3.frac (297346679025188458361157567869325182798813801750674471311223518188378706592686902222789039138813535104361934760267498330954737333928063782906675658416056415) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((86791687271 : Int) * 549755813888 - (43395843635 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G039082F04AtanUp - q11EdgeS003G039082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((297346679025188458361157567869325182798813801750674471311223518188378706592686902222789039138813535104361934760267498330954737333928063782906675658416056415 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (297346679028621543406298775634524988639048986717531053423927219982579163752021005493666391247170937165213863369664334368854243225732884438777611713387292767 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G039082F04AtanDown * q11EdgeS003G039082F04AtanH0) + ((q11EdgeS003G039082F04AtanDown * q11EdgeS003G039082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G039082F04AtanUp - q11EdgeS003G039082F04AtanDown)) = N3.frac (297346679028621543406298775634524988639048986717531053423927219982579163752021005493666391247170937165213863369664334368854243225732884438777611713387292767) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G039082F04AtanSeries.lo = N3.frac (297346679025185775556856263475696472801045751062469685277070173293496875049084144480044641064858268458367813805706277871376674768434094295083806197966837665) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_085db1c958582bf7
  have hBridge52 : q11EdgeS003G039082F04AtanSeries.hi = N3.frac (297346679028621543406298775634524988639048986717531053423927219982579163752021005493666391247170937165213863369664334368854243225732884438777611713387292767) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d299fa944702248b
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (297346679025185775556856263475696472801045751062469685277070173293496875049084144480044641064858268458367813805706277871376674768434094295083806197966837665 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (297346679025185775556856263475696472801045751062469685277070173293496875049084144480044641064858268458367813805706277871376674768434094295083806197966837665 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G039082F04AtanDown * q11EdgeS003G039082F04AtanH0) - ((q11EdgeS003G039082F04AtanDown * q11EdgeS003G039082F04AtanP6) / (13 : Rat))) = q11EdgeS003G039082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (297346679028621543406298775634524988639048986717531053423927219982579163752021005493666391247170937165213863369664334368854243225732884438777611713387292767 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (297346679028621543406298775634524988639048986717531053423927219982579163752021005493666391247170937165213863369664334368854243225732884438777611713387292767 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G039082F04AtanDown * q11EdgeS003G039082F04AtanH0) + ((q11EdgeS003G039082F04AtanDown * q11EdgeS003G039082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G039082F04AtanUp - q11EdgeS003G039082F04AtanDown)) = q11EdgeS003G039082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e68e7cae679db78f : q11EdgeS003G039082F04AtanShifted.lo = N3.frac (297346679025185775556856263475696472801045751062469685277070173293496875049084144480044641064858268458367813805706277871376674768434094295083806197966837665) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G039082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eedae1d6b72d5253 : q11EdgeS003G039082F04AtanShifted.hi = N3.frac (297346679028621543406298775634524988639048986717531053423927219982579163752021005493666391247170937165213863369664334368854243225732884438777611713387292767) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G039082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F04AtanShifted_exact : atanS q11EdgeS003G039082F04AtanReduced = q11EdgeS003G039082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G039082F04AtanReduced q11EdgeS003G039082F04AtanRatio q11EdgeS003G039082F04AtanIndex q11EdgeS003G039082F04AtanSeries q11EdgeS003G039082F04AtanShifted
    q11EdgeS003G039082F04AtanIndex_exact q11EdgeS003G039082F04AtanRatio_exact q11EdgeS003G039082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082F04AtanSeries.lo = N3.frac (297346679025185775556856263475696472801045751062469685277070173293496875049084144480044641064858268458367813805706277871376674768434094295083806197966837665) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_085db1c958582bf7
  have hBridge5 : q11EdgeS003G039082F04AtanSeries.hi = N3.frac (297346679028621543406298775634524988639048986717531053423927219982579163752021005493666391247170937165213863369664334368854243225732884438777611713387292767) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d299fa944702248b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (297346679025185775556856263475696472801045751062469685277070173293496875049084144480044641064858268458367813805706277871376674768434094295083806197966837665 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (297346679025185775556856263475696472801045751062469685277070173293496875049084144480044641064858268458367813805706277871376674768434094295083806197966837665 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G039082F04AtanSeries.lo) = N3.frac (297346679025185775556856263475696472801045751062469685277070173293496875049084144480044641064858268458367813805706277871376674768434094295083806197966837665) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (297346679028621543406298775634524988639048986717531053423927219982579163752021005493666391247170937165213863369664334368854243225732884438777611713387292767 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (297346679028621543406298775634524988639048986717531053423927219982579163752021005493666391247170937165213863369664334368854243225732884438777611713387292767 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G039082F04AtanSeries.hi) = N3.frac (297346679028621543406298775634524988639048986717531053423927219982579163752021005493666391247170937165213863369664334368854243225732884438777611713387292767) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G039082F04AtanShifted.lo = N3.frac (297346679025185775556856263475696472801045751062469685277070173293496875049084144480044641064858268458367813805706277871376674768434094295083806197966837665) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e68e7cae679db78f
  have hBridge17 : q11EdgeS003G039082F04AtanShifted.hi = N3.frac (297346679028621543406298775634524988639048986717531053423927219982579163752021005493666391247170937165213863369664334368854243225732884438777611713387292767) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eedae1d6b72d5253
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (297346679025185775556856263475696472801045751062469685277070173293496875049084144480044641064858268458367813805706277871376674768434094295083806197966837665 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (297346679025185775556856263475696472801045751062469685277070173293496875049084144480044641064858268458367813805706277871376674768434094295083806197966837665 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G039082F04AtanSeries.lo) = q11EdgeS003G039082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (297346679028621543406298775634524988639048986717531053423927219982579163752021005493666391247170937165213863369664334368854243225732884438777611713387292767 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (297346679028621543406298775634524988639048986717531053423927219982579163752021005493666391247170937165213863369664334368854243225732884438777611713387292767 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G039082F04AtanSeries.hi) = q11EdgeS003G039082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G039082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9e5def8324ae074e : q11EdgeS003G039082F04AtanPositive.lo = N3.frac (537106018396116797510793799695874883302200871815590109386000161709366877338339101560033486496353170854127445610598188190475886910625317762893767730058491986630643792288721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G039082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ebc33675f8aff21d : q11EdgeS003G039082F04AtanPositive.hi = N3.frac (537106018396444457868108490933344725715764646332786961710938141668137204901009622633578533739497290600183984472014724679067258910859360016265570060506877155264215368524847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G039082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082F04AtanPositive_exact : atanP q11EdgeS003G039082F04AtanMagnitude = q11EdgeS003G039082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G039082F04AtanMagnitude q11EdgeS003G039082F04AtanReduced q11EdgeS003G039082F04AtanShifted q11EdgeS003G039082F04AtanPositive
    q11EdgeS003G039082F04AtanReduced_exact q11EdgeS003G039082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082F04AtanMagnitude = N3.frac (35861346226651408069741) (2830772015650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt7 : (1 : Int) * 2830772015650000000000 < (35861346226651408069741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33030574211001408069740 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G039082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G039082F04AtanShifted.lo = N3.frac (297346679025185775556856263475696472801045751062469685277070173293496875049084144480044641064858268458367813805706277871376674768434094295083806197966837665) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e68e7cae679db78f
  have hBridge24 : q11EdgeS003G039082F04AtanShifted.hi = N3.frac (297346679028621543406298775634524988639048986717531053423927219982579163752021005493666391247170937165213863369664334368854243225732884438777611713387292767) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eedae1d6b72d5253
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (297346679028621543406298775634524988639048986717531053423927219982579163752021005493666391247170937165213863369664334368854243225732884438777611713387292767 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (537106018396116797510793799695874883302200871815590109386000161709366877338339101560033486496353170854127445610598188190475886910625317762893767730058491986630643792288721 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G039082F04AtanShifted.hi) = N3.frac (537106018396116797510793799695874883302200871815590109386000161709366877338339101560033486496353170854127445610598188190475886910625317762893767730058491986630643792288721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (297346679025185775556856263475696472801045751062469685277070173293496875049084144480044641064858268458367813805706277871376674768434094295083806197966837665 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (537106018396444457868108490933344725715764646332786961710938141668137204901009622633578533739497290600183984472014724679067258910859360016265570060506877155264215368524847 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G039082F04AtanShifted.lo) = N3.frac (537106018396444457868108490933344725715764646332786961710938141668137204901009622633578533739497290600183984472014724679067258910859360016265570060506877155264215368524847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G039082F04AtanPositive.lo = N3.frac (537106018396116797510793799695874883302200871815590109386000161709366877338339101560033486496353170854127445610598188190475886910625317762893767730058491986630643792288721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9e5def8324ae074e
  have hBridge46 : q11EdgeS003G039082F04AtanPositive.hi = N3.frac (537106018396444457868108490933344725715764646332786961710938141668137204901009622633578533739497290600183984472014724679067258910859360016265570060506877155264215368524847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ebc33675f8aff21d
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (537106018396116797510793799695874883302200871815590109386000161709366877338339101560033486496353170854127445610598188190475886910625317762893767730058491986630643792288721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (537106018396116797510793799695874883302200871815590109386000161709366877338339101560033486496353170854127445610598188190475886910625317762893767730058491986630643792288721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G039082F04AtanShifted.hi) = q11EdgeS003G039082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (537106018396444457868108490933344725715764646332786961710938141668137204901009622633578533739497290600183984472014724679067258910859360016265570060506877155264215368524847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (537106018396444457868108490933344725715764646332786961710938141668137204901009622633578533739497290600183984472014724679067258910859360016265570060506877155264215368524847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G039082F04AtanShifted.lo) = q11EdgeS003G039082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G039082F04AtanValue_exact : atanI q11EdgeS003G039082F04AtanArgument = q11EdgeS003G039082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G039082F04AtanArgument q11EdgeS003G039082F04AtanMagnitude q11EdgeS003G039082F04AtanPositive q11EdgeS003G039082F04AtanValue
    q11EdgeS003G039082F04AtanMagnitude_exact q11EdgeS003G039082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082F04AtanArgument = N3.frac (35861346226651408069741) (2830772015650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2830772015650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2830772015649999999999 rfl
  have hInt7 : (0 : Int) * 2830772015650000000000 ≤ (35861346226651408069741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35861346226651408069741 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G039082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G039082F04AtanPositive.lo = N3.frac (537106018396116797510793799695874883302200871815590109386000161709366877338339101560033486496353170854127445610598188190475886910625317762893767730058491986630643792288721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9e5def8324ae074e
  have hBridge10 : q11EdgeS003G039082F04AtanPositive.hi = N3.frac (537106018396444457868108490933344725715764646332786961710938141668137204901009622633578533739497290600183984472014724679067258910859360016265570060506877155264215368524847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ebc33675f8aff21d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1640496733813 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (537106018396116797510793799695874883302200871815590109386000161709366877338339101560033486496353170854127445610598188190475886910625317762893767730058491986630643792288721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 90037706551900960344923538167609442485434830044232938063898693780266643606144556662917051503327202283855404629374930775071358205118045978357950865173585742201263275114496 rfl
  have hInt13 : (537106018396116797510793799695874883302200871815590109386000161709366877338339101560033486496353170854127445610598188190475886910625317762893767730058491986630643792288721 : Int) * 1099511627776 < ((1640496733813 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 269947351877497747015291622705435488695225914496806743191655162850325023530204479774380070832659987068834269898276298225441804199934218499393962038301614257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS003G039082F04AtanPositive.lo) = N3.frac (1640496733813) 1099511627776 := root129_rdn_cert (1640496733813 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1640496733815 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (537106018396444457868108490933344725715764646332786961710938141668137204901009622633578533739497290600183984472014724679067258910859360016265570060506877155264215368524847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 90319020951244203774018573142274811894513689919241679521173062910258255613421425397832287316628813375863445836922383061039046773259186390820262676612927210190240871350271 rfl
  have hInt17 : (537106018396444457868108490933344725715764646332786961710938141668137204901009622633578533739497290600183984472014724679067258910859360016265570060506877155264215368524847 : Int) * 1099511627776 ≤ (1640496733815 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 269666037478154503586196587730770119286147054621798001734380793720333411522927611039464835019358375976826228690728845939474115631793078086931650226862272789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS003G039082F04AtanPositive.hi) = N3.frac (1640496733815) 1099511627776 := root129_rup_cert (1640496733815 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G039082F04AtanValue.lo = N3.frac (1640496733813) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G039082F04AtanValue.hi = N3.frac (1640496733815) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1640496733813 : Int) * 1099511627776 = (1640496733813 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G039082F04AtanPositive.lo) = q11EdgeS003G039082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1640496733815 : Int) * 1099511627776 = (1640496733815 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G039082F04AtanPositive.hi) = q11EdgeS003G039082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G039082F04 : EV := ⟨⟨((1916975219315 : Rat) / 274877906944), ((7667900878215 : Rat) / 1099511627776)⟩, ⟨((4208932525787 : Rat) / 2199023255552), ((4208932526069 : Rat) / 2199023255552)⟩, ⟨((1640496733813 : Rat) / 1099511627776), ((1640496733815 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G039082F04AtU_exact : edge q11EdgeS003G039082F04U q11EdgeS003G039082Y = q11EdgeS003G039082F04 := by
  refine q11Edge082_exact q11EdgeS003G039082F04U q11EdgeS003G039082Y q11EdgeS003G039082F04LogArgument q11EdgeS003G039082F04AtanArgument q11EdgeS003G039082F04LogValue q11EdgeS003G039082F04AtanValue q11EdgeS003G039082F04
    q11EdgeS003G039082F04LogArgument_exact q11EdgeS003G039082F04AtanArgument_exact q11EdgeS003G039082F04LogValue_exact q11EdgeS003G039082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082F04U = N3.frac (35861346226651408069741) (5305610884788130045000) := rfl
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
  have hInt18 : (0 : Int) * 5305610884788130045000 ≤ (35861346226651408069741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35861346226651408069741 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G039082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1061122176957626009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061122176957626008 rfl
  have hInt22 : (0 : Int) * 1061122176957626009 ≤ (566154403130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 566154403130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G039082F04LogValue.lo = N3.frac (4208932525787) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G039082F04LogValue.hi = N3.frac (4208932526069) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4208932525787 : Int) * (2199023255552 : Int) = (4208932525787 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F04LogValue.lo) = N3.frac (4208932525787) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4208932526069 : Int) * (2199023255552 : Int) = (4208932526069 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F04LogValue.hi) = N3.frac (4208932526069) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G039082F04AtanValue.lo = N3.frac (1640496733813) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G039082F04AtanValue.hi = N3.frac (1640496733815) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4208932525787 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2009909270235 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F04LogValue.lo) - (1 : Rat)) = N3.frac (2009909270235) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2333432344111784185064448851968000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (35861346226651408069741 : Int) * (2009909270235 : Int) * (2333432344111784185064448851968000 : Int) = (14415610444810720500237664659091827 : Int) * 5305610884788130045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F04LogValue.lo) - (1 : Rat))) = N3.frac (14415610444810720500237664659091827) (2333432344111784185064448851968000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9114970094186656972908003328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (566154403130000000 : Int) * (1640496733813 : Int) * (9114970094186656972908003328 : Int) = (7256050384129793000271015625 : Int) * 1061122176957626009 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G039082Y * q11EdgeS003G039082F04AtanValue.lo) = N3.frac (7256050384129793000271015625) (9114970094186656972908003328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2333432344111784185064448851968000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9114970094186656972908003328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2333432344111784185064448851968000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((14415610444810720500237664659091827 : Int) * 9114970094186656972908003328 + (7256050384129793000271015625 : Int) * 2333432344111784185064448851968000) * (2333432344111784185064448851968000 : Int) = (16273159343147947508307044659091827 : Int) * 2333432344111784185064448851968000 * 9114970094186656972908003328 := rfl
  have hBridge57 : ((q11EdgeS003G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082F04AtanValue.lo)) = N3.frac (16273159343147947508307044659091827) (2333432344111784185064448851968000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4208932526069 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2009909270517 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F04LogValue.hi) - (1 : Rat)) = N3.frac (2009909270517) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11667161720558920925322244259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (35861346226651408069741 : Int) * (2009909270517 : Int) * (11667161720558920925322244259840000 : Int) = (72078052234166502137104020371126097 : Int) * 5305610884788130045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F04LogValue.hi) - (1 : Rat))) = N3.frac (72078052234166502137104020371126097) (11667161720558920925322244259840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9114970094186656972908003328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (566154403130000000 : Int) * (1640496733815 : Int) * (9114970094186656972908003328 : Int) = (7256050384138639162819921875 : Int) * 1061122176957626009 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G039082Y * q11EdgeS003G039082F04AtanValue.hi) = N3.frac (7256050384138639162819921875) (9114970094186656972908003328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11667161720558920925322244259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9114970094186656972908003328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11667161720558920925322244259840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((72078052234166502137104020371126097 : Int) * 9114970094186656972908003328 + (7256050384138639162819921875 : Int) * 11667161720558920925322244259840000) * (11667161720558920925322244259840000 : Int) = (81365796725863960265513520371126097 : Int) * 11667161720558920925322244259840000 * 9114970094186656972908003328 := rfl
  have hBridge77 : ((q11EdgeS003G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082F04AtanValue.hi)) = N3.frac (81365796725863960265513520371126097) (11667161720558920925322244259840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2333432344111784185064448851968000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7667900877260 : Int) * 2333432344111784185064448851968000 ≤ (16273159343147947508307044659091827 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1214568692600413482154625180106752 rfl
  have hInt80 : (16273159343147947508307044659091827 : Int) * 1099511627776 < ((7667900877260 : Int)+1) * 2333432344111784185064448851968000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1118863651511370702909823671861247 rfl
  have hBridge81 : (rdn ((q11EdgeS003G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082F04AtanValue.lo))) = N3.frac (7667900877260) 1099511627776 := root129_rdn_cert (7667900877260 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11667161720558920925322244259840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7667900878215 : Int)-1) * 11667161720558920925322244259840000 < (81365796725863960265513520371126097 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7301169257937668816434131497910271 rfl
  have hInt84 : (81365796725863960265513520371126097 : Int) * 1099511627776 ≤ (7667900878215 : Int) * 11667161720558920925322244259840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4365992462621252108888112761929728 rfl
  have hBridge85 : (rup ((q11EdgeS003G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082F04AtanValue.hi))) = N3.frac (7667900878215) 1099511627776 := root129_rup_cert (7667900878215 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G039082F04.g.lo = N3.frac (1916975219315) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7667900877260 : Int) * 274877906944 = (1916975219315 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082F04AtanValue.lo))) = q11EdgeS003G039082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G039082F04.g.hi = N3.frac (7667900878215) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7667900878215 : Int) * 1099511627776 = (7667900878215 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082F04AtanValue.hi))) = q11EdgeS003G039082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G039082F04.l.lo = N3.frac (4208932525787) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4208932525787 : Int) * 2199023255552 = (4208932525787 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F04LogValue.lo) = q11EdgeS003G039082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G039082F04.l.hi = N3.frac (4208932526069) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4208932526069 : Int) * 2199023255552 = (4208932526069 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082F04LogValue.hi) = q11EdgeS003G039082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G039082F04.a.lo = N3.frac (1640496733813) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1640496733813 : Int) * 1099511627776 = (1640496733813 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G039082F04AtanValue.lo = q11EdgeS003G039082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G039082F04.a.hi = N3.frac (1640496733815) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1640496733815 : Int) * 1099511627776 = (1640496733815 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G039082F04AtanValue.hi = q11EdgeS003G039082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G039082F04_exact : edge (q11EdgeS003G039082X + frequencyEdge 4) q11EdgeS003G039082Y = q11EdgeS003G039082F04 := by
  rw [q11EdgeS003G039082F04U_exact]
  exact q11EdgeS003G039082F04AtU_exact

end Li2Lean.P0.Q11Data
end
