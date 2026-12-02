/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G007.Coordinates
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
def q11EdgeS001G007082F03U : Rat := ((29554250530115688541509 : Rat) / 5006642345846226205000)
def q11EdgeS001G007082F03LogArgument : Rat := ((873627890026104431386630464338176479615997081 : Rat) / 25066467579220602928519400240028702025000000)
def q11EdgeS001G007082F03AtanArgument : Rat := ((29554250530115688541509 : Rat) / 417331557950000000000)
theorem q11EdgeS001G007082F03U_exact : q11EdgeS001G007082X + frequencyEdge 3 = q11EdgeS001G007082F03U := by
  have hBridge1 : q11EdgeS001G007082X = N3.frac (12031002319653896824009) (5006642345846226205000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031002319653896824009 : Int) * 2 + (7 : Int) * 5006642345846226205000) * (5006642345846226205000 : Int) = (29554250530115688541509 : Int) * 5006642345846226205000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G007082X + frequencyEdge 3) = N3.frac (29554250530115688541509) (5006642345846226205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G007082F03U = N3.frac (29554250530115688541509) (5006642345846226205000) := rfl
  have hInt9 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29554250530115688541509 : Int) * 5006642345846226205000 = (29554250530115688541509 : Int) * 5006642345846226205000 := rfl
  have hBridge12 : (q11EdgeS001G007082X + frequencyEdge 3) = q11EdgeS001G007082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G007082F03LogArgument_exact : q11EdgeS001G007082F03U ^ 2 + q11EdgeS001G007082Y ^ 2 = q11EdgeS001G007082F03LogArgument := by
  have hBridge1 : q11EdgeS001G007082F03U = N3.frac (29554250530115688541509) (5006642345846226205000) := rfl
  have hInt2 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29554250530115688541509 : Int) * (29554250530115688541509 : Int) * (25066467579220602928519400240028702025000000 : Int) = (873453724396843457178427964338176479615997081 : Int) * 5006642345846226205000 * 5006642345846226205000 := rfl
  have hBridge6 : (q11EdgeS001G007082F03U * q11EdgeS001G007082F03U) = N3.frac (873453724396843457178427964338176479615997081) (25066467579220602928519400240028702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F03U ^ 2) = (q11EdgeS001G007082F03U * q11EdgeS001G007082F03U) := pow_two q11EdgeS001G007082F03U
  have hBridge8 : (q11EdgeS001G007082F03U ^ 2) = N3.frac (873453724396843457178427964338176479615997081) (25066467579220602928519400240028702025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082Y = N3.frac (83466311590000000) (1001328469169245241) := rfl
  have hInt10 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002658703168824117140776009601148081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (83466311590000000 : Int) * (83466311590000000 : Int) * (1002658703168824117140776009601148081 : Int) = (6966625170438968328100000000000000 : Int) * 1001328469169245241 * 1001328469169245241 := rfl
  have hBridge14 : (q11EdgeS001G007082Y * q11EdgeS001G007082Y) = N3.frac (6966625170438968328100000000000000) (1002658703168824117140776009601148081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G007082Y ^ 2) = (q11EdgeS001G007082Y * q11EdgeS001G007082Y) := pow_two q11EdgeS001G007082Y
  have hBridge16 : (q11EdgeS001G007082Y ^ 2) = N3.frac (6966625170438968328100000000000000) (1002658703168824117140776009601148081) := hBridge15.trans hBridge14
  have hInt17 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1002658703168824117140776009601148081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((873453724396843457178427964338176479615997081 : Int) * 1002658703168824117140776009601148081 + (6966625170438968328100000000000000 : Int) * 25066467579220602928519400240028702025000000) * (25066467579220602928519400240028702025000000 : Int) = (873627890026104431386630464338176479615997081 : Int) * 25066467579220602928519400240028702025000000 * 1002658703168824117140776009601148081 := rfl
  have hBridge21 : ((q11EdgeS001G007082F03U ^ 2) + (q11EdgeS001G007082Y ^ 2)) = N3.frac (873627890026104431386630464338176479615997081) (25066467579220602928519400240028702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G007082F03LogArgument = N3.frac (873627890026104431386630464338176479615997081) (25066467579220602928519400240028702025000000) := rfl
  have hInt23 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (873627890026104431386630464338176479615997081 : Int) * 25066467579220602928519400240028702025000000 = (873627890026104431386630464338176479615997081 : Int) * 25066467579220602928519400240028702025000000 := rfl
  have hBridge26 : ((q11EdgeS001G007082F03U ^ 2) + (q11EdgeS001G007082Y ^ 2)) = q11EdgeS001G007082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G007082F03AtanArgument_exact : q11EdgeS001G007082F03U / q11EdgeS001G007082Y = q11EdgeS001G007082F03AtanArgument := by
  have hBridge1 : q11EdgeS001G007082F03U = N3.frac (29554250530115688541509) (5006642345846226205000) := rfl
  have hBridge2 : q11EdgeS001G007082Y = N3.frac (83466311590000000) (1001328469169245241) := rfl
  have hInt3 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (83466311590000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29554250530115688541509 : Int) * 1001328469169245241 * (417331557950000000000 : Int) = (29554250530115688541509 : Int) * 5006642345846226205000 * (83466311590000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G007082F03U / q11EdgeS001G007082Y) = N3.frac (29554250530115688541509) (417331557950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G007082F03AtanArgument = N3.frac (29554250530115688541509) (417331557950000000000) := rfl
  have hInt10 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29554250530115688541509 : Int) * 417331557950000000000 = (29554250530115688541509 : Int) * 417331557950000000000 := rfl
  have hBridge13 : (q11EdgeS001G007082F03U / q11EdgeS001G007082Y) = q11EdgeS001G007082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G007082F03LogK : Int := 5
def q11EdgeS001G007082F03LogDown : Rat := ((598760587973 : Rat) / 549755813888)
def q11EdgeS001G007082F03LogUp : Rat := ((1197521175947 : Rat) / 1099511627776)
def q11EdgeS001G007082F03LogY : Rat := ((49004774085 : Rat) / 1148516401861)
theorem q11EdgeS001G007082F03LogK_exact : logRed q11EdgeS001G007082F03LogArgument = q11EdgeS001G007082F03LogK := by
  have hBridge1 : q11EdgeS001G007082F03LogArgument = N3.frac (873627890026104431386630464338176479615997081) (25066467579220602928519400240028702025000000) := rfl
  have hInt2 : (25066467579220602928519400240028702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10217068395765435578385513736805947318777321 : Int) * 873627890026104431386630464338176479615997081 + (-356089898851335821308978769923837679194323489 : Int) * 25066467579220602928519400240028702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G007082F03LogArgument.num = (873627890026104431386630464338176479615997081 : Int) ∧ q11EdgeS001G007082F03LogArgument.den = (25066467579220602928519400240028702025000000 : Nat) := N3.canonical hInt2 (10217068395765435578385513736805947318777321) (-356089898851335821308978769923837679194323489) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 873627890026104431386630464338176479615997081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (873627890026104431386630464338176479615997081 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 873627890026104431386630464338176479615997081 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25066467579220602928519400240028702025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25066467579220602928519400240028702025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25066467579220602928519400240028702025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (802126962535059293712620807680918464800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (873627890026104431386630464338176479615997081 : Int) * 1 * (802126962535059293712620807680918464800000000 : Int) = (873627890026104431386630464338176479615997081 : Int) * 25066467579220602928519400240028702025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G007082F03LogArgument / pow2z (5 : Int)) = N3.frac (873627890026104431386630464338176479615997081) (802126962535059293712620807680918464800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (802126962535059293712620807680918464800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 802126962535059293712620807680918464799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (873627890026104431386630464338176479615997081 : Int) * 3 ≤ (4 : Int) * 802126962535059293712620807680918464800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 587624180061923880690591837709144420352008757 rfl
  have hBridge42 : (q11EdgeS001G007082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (802126962535059293712620807680918464800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 802126962535059293712620807680918464799999999 rfl
  have hInt45 : (2 : Int) * 802126962535059293712620807680918464800000000 ≤ (873627890026104431386630464338176479615997081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1016629745008194706734649777652692509247991243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G007082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G007082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G007082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 873627890026104431386630464338176479615997081 : Int) - (Nat.log2 25066467579220602928519400240028702025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G007082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS001G007082F03LogDown_exact : rdn (q11EdgeS001G007082F03LogArgument / pow2z q11EdgeS001G007082F03LogK) = q11EdgeS001G007082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G007082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G007082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G007082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F03LogArgument = N3.frac (873627890026104431386630464338176479615997081) (25066467579220602928519400240028702025000000) := rfl
  have hInt10 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (802126962535059293712620807680918464800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (873627890026104431386630464338176479615997081 : Int) * 1 * (802126962535059293712620807680918464800000000 : Int) = (873627890026104431386630464338176479615997081 : Int) * 25066467579220602928519400240028702025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082F03LogArgument / pow2z q11EdgeS001G007082F03LogK) = N3.frac (873627890026104431386630464338176479615997081) (802126962535059293712620807680918464800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (802126962535059293712620807680918464800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1197521175946 : Int) * 802126962535059293712620807680918464800000000 ≤ (873627890026104431386630464338176479615997081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 137107826507092852617350529501226238774521856 rfl
  have hInt18 : (873627890026104431386630464338176479615997081 : Int) * 1099511627776 < ((1197521175946 : Int)+1) * 802126962535059293712620807680918464800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 665019136027966441095270278179692226025478143 rfl
  have hBridge19 : (rdn (q11EdgeS001G007082F03LogArgument / pow2z q11EdgeS001G007082F03LogK)) = N3.frac (1197521175946) 1099511627776 := root129_rdn_cert (1197521175946 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G007082F03LogDown = N3.frac (598760587973) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197521175946 : Int) * 549755813888 = (598760587973 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G007082F03LogArgument / pow2z q11EdgeS001G007082F03LogK)) = q11EdgeS001G007082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G007082F03LogUp_exact : rup (q11EdgeS001G007082F03LogArgument / pow2z q11EdgeS001G007082F03LogK) = q11EdgeS001G007082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G007082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G007082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G007082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F03LogArgument = N3.frac (873627890026104431386630464338176479615997081) (25066467579220602928519400240028702025000000) := rfl
  have hInt10 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (802126962535059293712620807680918464800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (873627890026104431386630464338176479615997081 : Int) * 1 * (802126962535059293712620807680918464800000000 : Int) = (873627890026104431386630464338176479615997081 : Int) * 25066467579220602928519400240028702025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082F03LogArgument / pow2z q11EdgeS001G007082F03LogK) = N3.frac (873627890026104431386630464338176479615997081) (802126962535059293712620807680918464800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (802126962535059293712620807680918464800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1197521175947 : Int)-1) * 802126962535059293712620807680918464800000000 < (873627890026104431386630464338176479615997081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137107826507092852617350529501226238774521855 rfl
  have hInt18 : (873627890026104431386630464338176479615997081 : Int) * 1099511627776 ≤ (1197521175947 : Int) * 802126962535059293712620807680918464800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 665019136027966441095270278179692226025478144 rfl
  have hBridge19 : (rup (q11EdgeS001G007082F03LogArgument / pow2z q11EdgeS001G007082F03LogK)) = N3.frac (1197521175947) 1099511627776 := root129_rup_cert (1197521175947 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G007082F03LogUp = N3.frac (1197521175947) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197521175947 : Int) * 1099511627776 = (1197521175947 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G007082F03LogArgument / pow2z q11EdgeS001G007082F03LogK)) = q11EdgeS001G007082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G007082F03LogY_exact : logCoordinate q11EdgeS001G007082F03LogDown = q11EdgeS001G007082F03LogY := by
  have hBridge1 : q11EdgeS001G007082F03LogDown = N3.frac (598760587973) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((598760587973 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (49004774085 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G007082F03LogDown - (1 : Rat)) = N3.frac (49004774085) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((598760587973 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1148516401861 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G007082F03LogDown + (1 : Rat)) = N3.frac (1148516401861) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1148516401861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1148516401861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49004774085 : Int) * 549755813888 * (1148516401861 : Int) = (49004774085 : Int) * 549755813888 * (1148516401861 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G007082F03LogDown - (1 : Rat)) / (q11EdgeS001G007082F03LogDown + (1 : Rat))) = N3.frac (49004774085) (1148516401861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G007082F03LogDown = ((q11EdgeS001G007082F03LogDown - (1 : Rat)) / (q11EdgeS001G007082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G007082F03LogDown = N3.frac (49004774085) (1148516401861) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G007082F03LogY = N3.frac (49004774085) (1148516401861) := rfl
  have hInt23 : (1148516401861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1148516401861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49004774085 : Int) * 1148516401861 = (49004774085 : Int) * 1148516401861 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G007082F03LogDown = q11EdgeS001G007082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G007082F03LogH0 : Rat := ((307699295394766974922741671113743125157504958598422950552763632789831119612529531434918450755151741409687613300601954181052 : Rat) / 307512477438088121085254357860472163594787587255560777284973933689943151422104969016352059253708784643281394206573463986277)
def q11EdgeS001G007082F03LogH1 : Rat := ((233379706626755425616460845816073867273081515028626767319340579409405604351961800154260451882420557 : Rat) / 699374178052237682797720750338186559595566276169087809500881175148564319266364244738621221877346311)
def q11EdgeS001G007082F03LogH2 : Rat := ((176961634683889036960216347141305886805854316536615043471139844425562642272 : Rat) / 883657442674589545909219810585780889490235959492501928619911456414198686985)
def q11EdgeS001G007082F03LogH3 : Rat := ((19167122790910679575991478681765528399425404167751 : Rat) / 133979863798037827352248419750398357681894118076157)
def q11EdgeS001G007082F03LogH4 : Rat := ((14531602389729215475181556 : Rat) / 130589902609030066382068779)
def q11EdgeS001G007082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G007082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G007082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G007082F03LogP1 : Rat := ((2401467883121887587225 : Rat) / 1319089925343738044263321)
def q11EdgeS001G007082F03LogP2 : Rat := ((5767047993665919941129253773269531983200625 : Rat) / 1739998231143348407172057399355822827037585949041)
def q11EdgeS001G007082F03LogP3 : Rat := ((13849380537211225735629869752597603744386146936064168414362015625 : Rat) / 2295214136817115703660311196326703609065547946733771243168601185491425161)
def q11EdgeS001G007082F03LogP4 : Rat := ((33258842561246112569419731621437051754689003013796807962944604284384311997219000390625 : Rat) / 3027593844381981310812643940857950474439680849216830344159658766876901815005905821379312648819681)
def q11EdgeS001G007082F03LogP5 : Rat := ((79870042240639839867750521385857910500738434716519735368522567606103108712929016289433036664414613759765625 : Rat) / 3993668538156988585522783868317820306425812821500789315389271866103157810676687909303273496801412787575083041643811220601)
def q11EdgeS001G007082F03LogP6 : Rat := ((191805341264485099552936267486332896608969782703029353411585882659917522339026351583448062786964859042157485333129992812744140625 : Rat) / 5268007933845137524245144473104528299825468546241120856758789893361041231904824278650738475357816105409662389759598184206004200208330258863875921)
theorem q11EdgeS001G007082F03LogH6_exact : hsum (q11EdgeS001G007082F03LogY ^ 2) 6 0 = q11EdgeS001G007082F03LogH6 := by
  have hBridge1 : q11EdgeS001G007082F03LogY = N3.frac (49004774085) (1148516401861) := rfl
  have hInt2 : (1148516401861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148516401861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319089925343738044263321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49004774085 : Int) * (49004774085 : Int) * (1319089925343738044263321 : Int) = (2401467883121887587225 : Int) * 1148516401861 * 1148516401861 := rfl
  have hBridge6 : (q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogY) = N3.frac (2401467883121887587225) (1319089925343738044263321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F03LogY ^ 2) = (q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogY) := pow_two q11EdgeS001G007082F03LogY
  have hBridge8 : (q11EdgeS001G007082F03LogY ^ 2) = N3.frac (2401467883121887587225) (1319089925343738044263321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G007082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G007082F03LogH5_exact : hsum (q11EdgeS001G007082F03LogY ^ 2) 5 1 = q11EdgeS001G007082F03LogH5 := by
  have hBridge1 : q11EdgeS001G007082F03LogY = N3.frac (49004774085) (1148516401861) := rfl
  have hInt2 : (1148516401861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148516401861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319089925343738044263321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49004774085 : Int) * (49004774085 : Int) * (1319089925343738044263321 : Int) = (2401467883121887587225 : Int) * 1148516401861 * 1148516401861 := rfl
  have hBridge6 : (q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogY) = N3.frac (2401467883121887587225) (1319089925343738044263321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F03LogY ^ 2) = (q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogY) := pow_two q11EdgeS001G007082F03LogY
  have hBridge8 : (q11EdgeS001G007082F03LogY ^ 2) = N3.frac (2401467883121887587225) (1319089925343738044263321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1319089925343738044263321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2401467883121887587225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1319089925343738044263321 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G007082F03LogY ^ 2) * q11EdgeS001G007082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G007082F03LogY ^ 2) * q11EdgeS001G007082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G007082F03LogY ^ 2) * q11EdgeS001G007082F03LogH6)) = q11EdgeS001G007082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082F03LogY ^ 2) 5 0 q11EdgeS001G007082F03LogH6 q11EdgeS001G007082F03LogH5 q11EdgeS001G007082F03LogH6_exact hBridge32
theorem q11EdgeS001G007082F03LogH4_exact : hsum (q11EdgeS001G007082F03LogY ^ 2) 4 2 = q11EdgeS001G007082F03LogH4 := by
  have hBridge1 : q11EdgeS001G007082F03LogY = N3.frac (49004774085) (1148516401861) := rfl
  have hInt2 : (1148516401861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148516401861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319089925343738044263321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49004774085 : Int) * (49004774085 : Int) * (1319089925343738044263321 : Int) = (2401467883121887587225 : Int) * 1148516401861 * 1148516401861 := rfl
  have hBridge6 : (q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogY) = N3.frac (2401467883121887587225) (1319089925343738044263321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F03LogY ^ 2) = (q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogY) := pow_two q11EdgeS001G007082F03LogY
  have hBridge8 : (q11EdgeS001G007082F03LogY ^ 2) = N3.frac (2401467883121887587225) (1319089925343738044263321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F03LogH4 = N3.frac (14531602389729215475181556) (130589902609030066382068779) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1319089925343738044263321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14509989178781118486896531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2401467883121887587225 : Int) * (1 : Int) * (14509989178781118486896531 : Int) = (2401467883121887587225 : Int) * 1319089925343738044263321 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G007082F03LogY ^ 2) * q11EdgeS001G007082F03LogH5) = N3.frac (2401467883121887587225) (14509989178781118486896531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14509989178781118486896531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (130589902609030066382068779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14509989178781118486896531 + (2401467883121887587225 : Int) * 9) * (130589902609030066382068779 : Int) = (14531602389729215475181556 : Int) * 9 * 14509989178781118486896531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G007082F03LogY ^ 2) * q11EdgeS001G007082F03LogH5)) = N3.frac (14531602389729215475181556) (130589902609030066382068779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (130589902609030066382068779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (130589902609030066382068779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14531602389729215475181556 : Int) * 130589902609030066382068779 = (14531602389729215475181556 : Int) * 130589902609030066382068779 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G007082F03LogY ^ 2) * q11EdgeS001G007082F03LogH5)) = q11EdgeS001G007082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082F03LogY ^ 2) 4 1 q11EdgeS001G007082F03LogH5 q11EdgeS001G007082F03LogH4 q11EdgeS001G007082F03LogH5_exact hBridge32
theorem q11EdgeS001G007082F03LogH3_exact : hsum (q11EdgeS001G007082F03LogY ^ 2) 3 3 = q11EdgeS001G007082F03LogH3 := by
  have hBridge1 : q11EdgeS001G007082F03LogY = N3.frac (49004774085) (1148516401861) := rfl
  have hInt2 : (1148516401861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148516401861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319089925343738044263321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49004774085 : Int) * (49004774085 : Int) * (1319089925343738044263321 : Int) = (2401467883121887587225 : Int) * 1148516401861 * 1148516401861 := rfl
  have hBridge6 : (q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogY) = N3.frac (2401467883121887587225) (1319089925343738044263321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F03LogY ^ 2) = (q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogY) := pow_two q11EdgeS001G007082F03LogY
  have hBridge8 : (q11EdgeS001G007082F03LogY ^ 2) = N3.frac (2401467883121887587225) (1319089925343738044263321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F03LogH3 = N3.frac (19167122790910679575991478681765528399425404167751) (133979863798037827352248419750398357681894118076157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082F03LogH4 = N3.frac (14531602389729215475181556) (130589902609030066382068779) := rfl
  have hInt19 : (1319089925343738044263321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (130589902609030066382068779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19139980542576832478892631392914051097413445439451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2401467883121887587225 : Int) * (14531602389729215475181556 : Int) * (19139980542576832478892631392914051097413445439451 : Int) = (3877464047692442442692469835925328858851246900 : Int) * 1319089925343738044263321 * 130589902609030066382068779 := rfl
  have hBridge23 : ((q11EdgeS001G007082F03LogY ^ 2) * q11EdgeS001G007082F03LogH4) = N3.frac (3877464047692442442692469835925328858851246900) (19139980542576832478892631392914051097413445439451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19139980542576832478892631392914051097413445439451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (133979863798037827352248419750398357681894118076157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19139980542576832478892631392914051097413445439451 + (3877464047692442442692469835925328858851246900 : Int) * 7) * (133979863798037827352248419750398357681894118076157 : Int) = (19167122790910679575991478681765528399425404167751 : Int) * 7 * 19139980542576832478892631392914051097413445439451 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G007082F03LogY ^ 2) * q11EdgeS001G007082F03LogH4)) = N3.frac (19167122790910679575991478681765528399425404167751) (133979863798037827352248419750398357681894118076157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (133979863798037827352248419750398357681894118076157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (133979863798037827352248419750398357681894118076157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19167122790910679575991478681765528399425404167751 : Int) * 133979863798037827352248419750398357681894118076157 = (19167122790910679575991478681765528399425404167751 : Int) * 133979863798037827352248419750398357681894118076157 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G007082F03LogY ^ 2) * q11EdgeS001G007082F03LogH4)) = q11EdgeS001G007082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082F03LogY ^ 2) 3 2 q11EdgeS001G007082F03LogH4 q11EdgeS001G007082F03LogH3 q11EdgeS001G007082F03LogH4_exact hBridge32
theorem q11EdgeS001G007082F03LogH2_exact : hsum (q11EdgeS001G007082F03LogY ^ 2) 2 4 = q11EdgeS001G007082F03LogH2 := by
  have hBridge1 : q11EdgeS001G007082F03LogY = N3.frac (49004774085) (1148516401861) := rfl
  have hInt2 : (1148516401861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148516401861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319089925343738044263321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49004774085 : Int) * (49004774085 : Int) * (1319089925343738044263321 : Int) = (2401467883121887587225 : Int) * 1148516401861 * 1148516401861 := rfl
  have hBridge6 : (q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogY) = N3.frac (2401467883121887587225) (1319089925343738044263321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F03LogY ^ 2) = (q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogY) := pow_two q11EdgeS001G007082F03LogY
  have hBridge8 : (q11EdgeS001G007082F03LogY ^ 2) = N3.frac (2401467883121887587225) (1319089925343738044263321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F03LogH2 = N3.frac (176961634683889036960216347141305886805854316536615043471139844425562642272) (883657442674589545909219810585780889490235959492501928619911456414198686985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082F03LogH3 = N3.frac (19167122790910679575991478681765528399425404167751) (133979863798037827352248419750398357681894118076157) := rfl
  have hInt19 : (1319089925343738044263321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (133979863798037827352248419750398357681894118076157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (176731488534917909181843962117156177898047191898500385723982291282839737397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2401467883121887587225 : Int) * (19167122790910679575991478681765528399425404167751 : Int) * (176731488534917909181843962117156177898047191898500385723982291282839737397 : Int) = (46029229794225555674477004829941781561424927622931549431510628544580975 : Int) * 1319089925343738044263321 * 133979863798037827352248419750398357681894118076157 := rfl
  have hBridge23 : ((q11EdgeS001G007082F03LogY ^ 2) * q11EdgeS001G007082F03LogH3) = N3.frac (46029229794225555674477004829941781561424927622931549431510628544580975) (176731488534917909181843962117156177898047191898500385723982291282839737397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176731488534917909181843962117156177898047191898500385723982291282839737397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (883657442674589545909219810585780889490235959492501928619911456414198686985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 176731488534917909181843962117156177898047191898500385723982291282839737397 + (46029229794225555674477004829941781561424927622931549431510628544580975 : Int) * 5) * (883657442674589545909219810585780889490235959492501928619911456414198686985 : Int) = (176961634683889036960216347141305886805854316536615043471139844425562642272 : Int) * 5 * 176731488534917909181843962117156177898047191898500385723982291282839737397 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G007082F03LogY ^ 2) * q11EdgeS001G007082F03LogH3)) = N3.frac (176961634683889036960216347141305886805854316536615043471139844425562642272) (883657442674589545909219810585780889490235959492501928619911456414198686985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (883657442674589545909219810585780889490235959492501928619911456414198686985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (883657442674589545909219810585780889490235959492501928619911456414198686985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (176961634683889036960216347141305886805854316536615043471139844425562642272 : Int) * 883657442674589545909219810585780889490235959492501928619911456414198686985 = (176961634683889036960216347141305886805854316536615043471139844425562642272 : Int) * 883657442674589545909219810585780889490235959492501928619911456414198686985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G007082F03LogY ^ 2) * q11EdgeS001G007082F03LogH3)) = q11EdgeS001G007082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082F03LogY ^ 2) 2 3 q11EdgeS001G007082F03LogH3 q11EdgeS001G007082F03LogH2 q11EdgeS001G007082F03LogH3_exact hBridge32
theorem q11EdgeS001G007082F03LogH1_exact : hsum (q11EdgeS001G007082F03LogY ^ 2) 1 5 = q11EdgeS001G007082F03LogH1 := by
  have hBridge1 : q11EdgeS001G007082F03LogY = N3.frac (49004774085) (1148516401861) := rfl
  have hInt2 : (1148516401861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148516401861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319089925343738044263321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49004774085 : Int) * (49004774085 : Int) * (1319089925343738044263321 : Int) = (2401467883121887587225 : Int) * 1148516401861 * 1148516401861 := rfl
  have hBridge6 : (q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogY) = N3.frac (2401467883121887587225) (1319089925343738044263321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F03LogY ^ 2) = (q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogY) := pow_two q11EdgeS001G007082F03LogY
  have hBridge8 : (q11EdgeS001G007082F03LogY ^ 2) = N3.frac (2401467883121887587225) (1319089925343738044263321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F03LogH1 = N3.frac (233379706626755425616460845816073867273081515028626767319340579409405604351961800154260451882420557) (699374178052237682797720750338186559595566276169087809500881175148564319266364244738621221877346311) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082F03LogH2 = N3.frac (176961634683889036960216347141305886805854316536615043471139844425562642272) (883657442674589545909219810585780889490235959492501928619911456414198686985) := rfl
  have hInt19 : (1319089925343738044263321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (883657442674589545909219810585780889490235959492501928619911456414198686985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (233124726017412560932573583446062186531855425389695936500293725049521439755454748246207073959115437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2401467883121887587225 : Int) * (176961634683889036960216347141305886805854316536615043471139844425562642272 : Int) * (233124726017412560932573583446062186531855425389695936500293725049521439755454748246207073959115437 : Int) = (84993536447621561295754123337226913742029879643610273015618119961388198835683969351125974435040 : Int) * 1319089925343738044263321 * 883657442674589545909219810585780889490235959492501928619911456414198686985 := rfl
  have hBridge23 : ((q11EdgeS001G007082F03LogY ^ 2) * q11EdgeS001G007082F03LogH2) = N3.frac (84993536447621561295754123337226913742029879643610273015618119961388198835683969351125974435040) (233124726017412560932573583446062186531855425389695936500293725049521439755454748246207073959115437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (233124726017412560932573583446062186531855425389695936500293725049521439755454748246207073959115437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (699374178052237682797720750338186559595566276169087809500881175148564319266364244738621221877346311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 233124726017412560932573583446062186531855425389695936500293725049521439755454748246207073959115437 + (84993536447621561295754123337226913742029879643610273015618119961388198835683969351125974435040 : Int) * 3) * (699374178052237682797720750338186559595566276169087809500881175148564319266364244738621221877346311 : Int) = (233379706626755425616460845816073867273081515028626767319340579409405604351961800154260451882420557 : Int) * 3 * 233124726017412560932573583446062186531855425389695936500293725049521439755454748246207073959115437 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G007082F03LogY ^ 2) * q11EdgeS001G007082F03LogH2)) = N3.frac (233379706626755425616460845816073867273081515028626767319340579409405604351961800154260451882420557) (699374178052237682797720750338186559595566276169087809500881175148564319266364244738621221877346311) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (699374178052237682797720750338186559595566276169087809500881175148564319266364244738621221877346311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (699374178052237682797720750338186559595566276169087809500881175148564319266364244738621221877346311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (233379706626755425616460845816073867273081515028626767319340579409405604351961800154260451882420557 : Int) * 699374178052237682797720750338186559595566276169087809500881175148564319266364244738621221877346311 = (233379706626755425616460845816073867273081515028626767319340579409405604351961800154260451882420557 : Int) * 699374178052237682797720750338186559595566276169087809500881175148564319266364244738621221877346311 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G007082F03LogY ^ 2) * q11EdgeS001G007082F03LogH2)) = q11EdgeS001G007082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082F03LogY ^ 2) 1 4 q11EdgeS001G007082F03LogH2 q11EdgeS001G007082F03LogH1 q11EdgeS001G007082F03LogH2_exact hBridge32
theorem q11EdgeS001G007082F03LogH0_exact : hsum (q11EdgeS001G007082F03LogY ^ 2) 0 6 = q11EdgeS001G007082F03LogH0 := by
  have hBridge1 : q11EdgeS001G007082F03LogY = N3.frac (49004774085) (1148516401861) := rfl
  have hInt2 : (1148516401861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148516401861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319089925343738044263321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49004774085 : Int) * (49004774085 : Int) * (1319089925343738044263321 : Int) = (2401467883121887587225 : Int) * 1148516401861 * 1148516401861 := rfl
  have hBridge6 : (q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogY) = N3.frac (2401467883121887587225) (1319089925343738044263321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F03LogY ^ 2) = (q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogY) := pow_two q11EdgeS001G007082F03LogY
  have hBridge8 : (q11EdgeS001G007082F03LogY ^ 2) = N3.frac (2401467883121887587225) (1319089925343738044263321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F03LogH0 = N3.frac (307699295394766974922741671113743125157504958598422950552763632789831119612529531434918450755151741409687613300601954181052) (307512477438088121085254357860472163594787587255560777284973933689943151422104969016352059253708784643281394206573463986277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082F03LogH1 = N3.frac (233379706626755425616460845816073867273081515028626767319340579409405604351961800154260451882420557) (699374178052237682797720750338186559595566276169087809500881175148564319266364244738621221877346311) := rfl
  have hInt19 : (1319089925343738044263321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (699374178052237682797720750338186559595566276169087809500881175148564319266364244738621221877346311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (307512477438088121085254357860472163594787587255560777284973933689943151422104969016352059253708784643281394206573463986277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2401467883121887587225 : Int) * (233379706626755425616460845816073867273081515028626767319340579409405604351961800154260451882420557 : Int) * (307512477438088121085254357860472163594787587255560777284973933689943151422104969016352059253708784643281394206573463986277 : Int) = (186817956678853837487313253270961562717371342862173267789699099887968190424562418566391501442956766406219094028490194775 : Int) * 1319089925343738044263321 * 699374178052237682797720750338186559595566276169087809500881175148564319266364244738621221877346311 := rfl
  have hBridge23 : ((q11EdgeS001G007082F03LogY ^ 2) * q11EdgeS001G007082F03LogH1) = N3.frac (186817956678853837487313253270961562717371342862173267789699099887968190424562418566391501442956766406219094028490194775) (307512477438088121085254357860472163594787587255560777284973933689943151422104969016352059253708784643281394206573463986277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (307512477438088121085254357860472163594787587255560777284973933689943151422104969016352059253708784643281394206573463986277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (307512477438088121085254357860472163594787587255560777284973933689943151422104969016352059253708784643281394206573463986277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 307512477438088121085254357860472163594787587255560777284973933689943151422104969016352059253708784643281394206573463986277 + (186817956678853837487313253270961562717371342862173267789699099887968190424562418566391501442956766406219094028490194775 : Int) * 1) * (307512477438088121085254357860472163594787587255560777284973933689943151422104969016352059253708784643281394206573463986277 : Int) = (307699295394766974922741671113743125157504958598422950552763632789831119612529531434918450755151741409687613300601954181052 : Int) * 1 * 307512477438088121085254357860472163594787587255560777284973933689943151422104969016352059253708784643281394206573463986277 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G007082F03LogY ^ 2) * q11EdgeS001G007082F03LogH1)) = N3.frac (307699295394766974922741671113743125157504958598422950552763632789831119612529531434918450755151741409687613300601954181052) (307512477438088121085254357860472163594787587255560777284973933689943151422104969016352059253708784643281394206573463986277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (307512477438088121085254357860472163594787587255560777284973933689943151422104969016352059253708784643281394206573463986277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (307512477438088121085254357860472163594787587255560777284973933689943151422104969016352059253708784643281394206573463986277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (307699295394766974922741671113743125157504958598422950552763632789831119612529531434918450755151741409687613300601954181052 : Int) * 307512477438088121085254357860472163594787587255560777284973933689943151422104969016352059253708784643281394206573463986277 = (307699295394766974922741671113743125157504958598422950552763632789831119612529531434918450755151741409687613300601954181052 : Int) * 307512477438088121085254357860472163594787587255560777284973933689943151422104969016352059253708784643281394206573463986277 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G007082F03LogY ^ 2) * q11EdgeS001G007082F03LogH1)) = q11EdgeS001G007082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082F03LogY ^ 2) 0 5 q11EdgeS001G007082F03LogH1 q11EdgeS001G007082F03LogH0 q11EdgeS001G007082F03LogH1_exact hBridge32
theorem q11EdgeS001G007082F03LogP0_exact : (q11EdgeS001G007082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G007082F03LogP0 := by
  have hBridge1 : q11EdgeS001G007082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G007082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G007082F03LogP1_exact : (q11EdgeS001G007082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G007082F03LogP1 := by
  have hBridge1 : q11EdgeS001G007082F03LogP1 = N3.frac (2401467883121887587225) (1319089925343738044263321) := rfl
  have hBridge2 : q11EdgeS001G007082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G007082F03LogY = N3.frac (49004774085) (1148516401861) := rfl
  have hInt4 : (1148516401861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148516401861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319089925343738044263321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49004774085 : Int) * (49004774085 : Int) * (1319089925343738044263321 : Int) = (2401467883121887587225 : Int) * 1148516401861 * 1148516401861 := rfl
  have hBridge8 : (q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogY) = N3.frac (2401467883121887587225) (1319089925343738044263321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F03LogY ^ 2) = (q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogY) := pow_two q11EdgeS001G007082F03LogY
  have hBridge10 : (q11EdgeS001G007082F03LogY ^ 2) = N3.frac (2401467883121887587225) (1319089925343738044263321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319089925343738044263321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1319089925343738044263321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2401467883121887587225 : Int) * (1319089925343738044263321 : Int) = (2401467883121887587225 : Int) * 1 * 1319089925343738044263321 := rfl
  have hBridge15 : (q11EdgeS001G007082F03LogP0 * (q11EdgeS001G007082F03LogY ^ 2)) = N3.frac (2401467883121887587225) (1319089925343738044263321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1319089925343738044263321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1319089925343738044263321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2401467883121887587225 : Int) * 1319089925343738044263321 = (2401467883121887587225 : Int) * 1319089925343738044263321 := rfl
  have hBridge19 : (q11EdgeS001G007082F03LogP0 * (q11EdgeS001G007082F03LogY ^ 2)) = q11EdgeS001G007082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F03LogY ^ 2) 0 q11EdgeS001G007082F03LogP0 q11EdgeS001G007082F03LogP1 q11EdgeS001G007082F03LogP0_exact hBridge19
theorem q11EdgeS001G007082F03LogP2_exact : (q11EdgeS001G007082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G007082F03LogP2 := by
  have hBridge1 : q11EdgeS001G007082F03LogP2 = N3.frac (5767047993665919941129253773269531983200625) (1739998231143348407172057399355822827037585949041) := rfl
  have hBridge2 : q11EdgeS001G007082F03LogP1 = N3.frac (2401467883121887587225) (1319089925343738044263321) := rfl
  have hBridge3 : q11EdgeS001G007082F03LogY = N3.frac (49004774085) (1148516401861) := rfl
  have hInt4 : (1148516401861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148516401861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319089925343738044263321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49004774085 : Int) * (49004774085 : Int) * (1319089925343738044263321 : Int) = (2401467883121887587225 : Int) * 1148516401861 * 1148516401861 := rfl
  have hBridge8 : (q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogY) = N3.frac (2401467883121887587225) (1319089925343738044263321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F03LogY ^ 2) = (q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogY) := pow_two q11EdgeS001G007082F03LogY
  have hBridge10 : (q11EdgeS001G007082F03LogY ^ 2) = N3.frac (2401467883121887587225) (1319089925343738044263321) := hBridge9.trans hBridge8
  have hInt11 : (1319089925343738044263321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319089925343738044263321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1739998231143348407172057399355822827037585949041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2401467883121887587225 : Int) * (2401467883121887587225 : Int) * (1739998231143348407172057399355822827037585949041 : Int) = (5767047993665919941129253773269531983200625 : Int) * 1319089925343738044263321 * 1319089925343738044263321 := rfl
  have hBridge15 : (q11EdgeS001G007082F03LogP1 * (q11EdgeS001G007082F03LogY ^ 2)) = N3.frac (5767047993665919941129253773269531983200625) (1739998231143348407172057399355822827037585949041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1739998231143348407172057399355822827037585949041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1739998231143348407172057399355822827037585949041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5767047993665919941129253773269531983200625 : Int) * 1739998231143348407172057399355822827037585949041 = (5767047993665919941129253773269531983200625 : Int) * 1739998231143348407172057399355822827037585949041 := rfl
  have hBridge19 : (q11EdgeS001G007082F03LogP1 * (q11EdgeS001G007082F03LogY ^ 2)) = q11EdgeS001G007082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F03LogY ^ 2) 1 q11EdgeS001G007082F03LogP1 q11EdgeS001G007082F03LogP2 q11EdgeS001G007082F03LogP1_exact hBridge19
theorem q11EdgeS001G007082F03LogP3_exact : (q11EdgeS001G007082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G007082F03LogP3 := by
  have hBridge1 : q11EdgeS001G007082F03LogP3 = N3.frac (13849380537211225735629869752597603744386146936064168414362015625) (2295214136817115703660311196326703609065547946733771243168601185491425161) := rfl
  have hBridge2 : q11EdgeS001G007082F03LogP2 = N3.frac (5767047993665919941129253773269531983200625) (1739998231143348407172057399355822827037585949041) := rfl
  have hBridge3 : q11EdgeS001G007082F03LogY = N3.frac (49004774085) (1148516401861) := rfl
  have hInt4 : (1148516401861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148516401861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319089925343738044263321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49004774085 : Int) * (49004774085 : Int) * (1319089925343738044263321 : Int) = (2401467883121887587225 : Int) * 1148516401861 * 1148516401861 := rfl
  have hBridge8 : (q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogY) = N3.frac (2401467883121887587225) (1319089925343738044263321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F03LogY ^ 2) = (q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogY) := pow_two q11EdgeS001G007082F03LogY
  have hBridge10 : (q11EdgeS001G007082F03LogY ^ 2) = N3.frac (2401467883121887587225) (1319089925343738044263321) := hBridge9.trans hBridge8
  have hInt11 : (1739998231143348407172057399355822827037585949041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319089925343738044263321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2295214136817115703660311196326703609065547946733771243168601185491425161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5767047993665919941129253773269531983200625 : Int) * (2401467883121887587225 : Int) * (2295214136817115703660311196326703609065547946733771243168601185491425161 : Int) = (13849380537211225735629869752597603744386146936064168414362015625 : Int) * 1739998231143348407172057399355822827037585949041 * 1319089925343738044263321 := rfl
  have hBridge15 : (q11EdgeS001G007082F03LogP2 * (q11EdgeS001G007082F03LogY ^ 2)) = N3.frac (13849380537211225735629869752597603744386146936064168414362015625) (2295214136817115703660311196326703609065547946733771243168601185491425161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2295214136817115703660311196326703609065547946733771243168601185491425161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2295214136817115703660311196326703609065547946733771243168601185491425161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13849380537211225735629869752597603744386146936064168414362015625 : Int) * 2295214136817115703660311196326703609065547946733771243168601185491425161 = (13849380537211225735629869752597603744386146936064168414362015625 : Int) * 2295214136817115703660311196326703609065547946733771243168601185491425161 := rfl
  have hBridge19 : (q11EdgeS001G007082F03LogP2 * (q11EdgeS001G007082F03LogY ^ 2)) = q11EdgeS001G007082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F03LogY ^ 2) 2 q11EdgeS001G007082F03LogP2 q11EdgeS001G007082F03LogP3 q11EdgeS001G007082F03LogP2_exact hBridge19
theorem q11EdgeS001G007082F03LogP4_exact : (q11EdgeS001G007082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G007082F03LogP4 := by
  have hBridge1 : q11EdgeS001G007082F03LogP4 = N3.frac (33258842561246112569419731621437051754689003013796807962944604284384311997219000390625) (3027593844381981310812643940857950474439680849216830344159658766876901815005905821379312648819681) := rfl
  have hBridge2 : q11EdgeS001G007082F03LogP3 = N3.frac (13849380537211225735629869752597603744386146936064168414362015625) (2295214136817115703660311196326703609065547946733771243168601185491425161) := rfl
  have hBridge3 : q11EdgeS001G007082F03LogY = N3.frac (49004774085) (1148516401861) := rfl
  have hInt4 : (1148516401861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148516401861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319089925343738044263321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49004774085 : Int) * (49004774085 : Int) * (1319089925343738044263321 : Int) = (2401467883121887587225 : Int) * 1148516401861 * 1148516401861 := rfl
  have hBridge8 : (q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogY) = N3.frac (2401467883121887587225) (1319089925343738044263321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F03LogY ^ 2) = (q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogY) := pow_two q11EdgeS001G007082F03LogY
  have hBridge10 : (q11EdgeS001G007082F03LogY ^ 2) = N3.frac (2401467883121887587225) (1319089925343738044263321) := hBridge9.trans hBridge8
  have hInt11 : (2295214136817115703660311196326703609065547946733771243168601185491425161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319089925343738044263321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3027593844381981310812643940857950474439680849216830344159658766876901815005905821379312648819681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13849380537211225735629869752597603744386146936064168414362015625 : Int) * (2401467883121887587225 : Int) * (3027593844381981310812643940857950474439680849216830344159658766876901815005905821379312648819681 : Int) = (33258842561246112569419731621437051754689003013796807962944604284384311997219000390625 : Int) * 2295214136817115703660311196326703609065547946733771243168601185491425161 * 1319089925343738044263321 := rfl
  have hBridge15 : (q11EdgeS001G007082F03LogP3 * (q11EdgeS001G007082F03LogY ^ 2)) = N3.frac (33258842561246112569419731621437051754689003013796807962944604284384311997219000390625) (3027593844381981310812643940857950474439680849216830344159658766876901815005905821379312648819681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3027593844381981310812643940857950474439680849216830344159658766876901815005905821379312648819681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3027593844381981310812643940857950474439680849216830344159658766876901815005905821379312648819681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33258842561246112569419731621437051754689003013796807962944604284384311997219000390625 : Int) * 3027593844381981310812643940857950474439680849216830344159658766876901815005905821379312648819681 = (33258842561246112569419731621437051754689003013796807962944604284384311997219000390625 : Int) * 3027593844381981310812643940857950474439680849216830344159658766876901815005905821379312648819681 := rfl
  have hBridge19 : (q11EdgeS001G007082F03LogP3 * (q11EdgeS001G007082F03LogY ^ 2)) = q11EdgeS001G007082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F03LogY ^ 2) 3 q11EdgeS001G007082F03LogP3 q11EdgeS001G007082F03LogP4 q11EdgeS001G007082F03LogP3_exact hBridge19
theorem q11EdgeS001G007082F03LogP5_exact : (q11EdgeS001G007082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G007082F03LogP5 := by
  have hBridge1 : q11EdgeS001G007082F03LogP5 = N3.frac (79870042240639839867750521385857910500738434716519735368522567606103108712929016289433036664414613759765625) (3993668538156988585522783868317820306425812821500789315389271866103157810676687909303273496801412787575083041643811220601) := rfl
  have hBridge2 : q11EdgeS001G007082F03LogP4 = N3.frac (33258842561246112569419731621437051754689003013796807962944604284384311997219000390625) (3027593844381981310812643940857950474439680849216830344159658766876901815005905821379312648819681) := rfl
  have hBridge3 : q11EdgeS001G007082F03LogY = N3.frac (49004774085) (1148516401861) := rfl
  have hInt4 : (1148516401861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148516401861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319089925343738044263321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49004774085 : Int) * (49004774085 : Int) * (1319089925343738044263321 : Int) = (2401467883121887587225 : Int) * 1148516401861 * 1148516401861 := rfl
  have hBridge8 : (q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogY) = N3.frac (2401467883121887587225) (1319089925343738044263321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F03LogY ^ 2) = (q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogY) := pow_two q11EdgeS001G007082F03LogY
  have hBridge10 : (q11EdgeS001G007082F03LogY ^ 2) = N3.frac (2401467883121887587225) (1319089925343738044263321) := hBridge9.trans hBridge8
  have hInt11 : (3027593844381981310812643940857950474439680849216830344159658766876901815005905821379312648819681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319089925343738044263321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3993668538156988585522783868317820306425812821500789315389271866103157810676687909303273496801412787575083041643811220601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33258842561246112569419731621437051754689003013796807962944604284384311997219000390625 : Int) * (2401467883121887587225 : Int) * (3993668538156988585522783868317820306425812821500789315389271866103157810676687909303273496801412787575083041643811220601 : Int) = (79870042240639839867750521385857910500738434716519735368522567606103108712929016289433036664414613759765625 : Int) * 3027593844381981310812643940857950474439680849216830344159658766876901815005905821379312648819681 * 1319089925343738044263321 := rfl
  have hBridge15 : (q11EdgeS001G007082F03LogP4 * (q11EdgeS001G007082F03LogY ^ 2)) = N3.frac (79870042240639839867750521385857910500738434716519735368522567606103108712929016289433036664414613759765625) (3993668538156988585522783868317820306425812821500789315389271866103157810676687909303273496801412787575083041643811220601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3993668538156988585522783868317820306425812821500789315389271866103157810676687909303273496801412787575083041643811220601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3993668538156988585522783868317820306425812821500789315389271866103157810676687909303273496801412787575083041643811220601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79870042240639839867750521385857910500738434716519735368522567606103108712929016289433036664414613759765625 : Int) * 3993668538156988585522783868317820306425812821500789315389271866103157810676687909303273496801412787575083041643811220601 = (79870042240639839867750521385857910500738434716519735368522567606103108712929016289433036664414613759765625 : Int) * 3993668538156988585522783868317820306425812821500789315389271866103157810676687909303273496801412787575083041643811220601 := rfl
  have hBridge19 : (q11EdgeS001G007082F03LogP4 * (q11EdgeS001G007082F03LogY ^ 2)) = q11EdgeS001G007082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F03LogY ^ 2) 4 q11EdgeS001G007082F03LogP4 q11EdgeS001G007082F03LogP5 q11EdgeS001G007082F03LogP4_exact hBridge19
theorem q11EdgeS001G007082F03LogP6_exact : (q11EdgeS001G007082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G007082F03LogP6 := by
  have hBridge1 : q11EdgeS001G007082F03LogP6 = N3.frac (191805341264485099552936267486332896608969782703029353411585882659917522339026351583448062786964859042157485333129992812744140625) (5268007933845137524245144473104528299825468546241120856758789893361041231904824278650738475357816105409662389759598184206004200208330258863875921) := rfl
  have hBridge2 : q11EdgeS001G007082F03LogP5 = N3.frac (79870042240639839867750521385857910500738434716519735368522567606103108712929016289433036664414613759765625) (3993668538156988585522783868317820306425812821500789315389271866103157810676687909303273496801412787575083041643811220601) := rfl
  have hBridge3 : q11EdgeS001G007082F03LogY = N3.frac (49004774085) (1148516401861) := rfl
  have hInt4 : (1148516401861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148516401861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319089925343738044263321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49004774085 : Int) * (49004774085 : Int) * (1319089925343738044263321 : Int) = (2401467883121887587225 : Int) * 1148516401861 * 1148516401861 := rfl
  have hBridge8 : (q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogY) = N3.frac (2401467883121887587225) (1319089925343738044263321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F03LogY ^ 2) = (q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogY) := pow_two q11EdgeS001G007082F03LogY
  have hBridge10 : (q11EdgeS001G007082F03LogY ^ 2) = N3.frac (2401467883121887587225) (1319089925343738044263321) := hBridge9.trans hBridge8
  have hInt11 : (3993668538156988585522783868317820306425812821500789315389271866103157810676687909303273496801412787575083041643811220601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319089925343738044263321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5268007933845137524245144473104528299825468546241120856758789893361041231904824278650738475357816105409662389759598184206004200208330258863875921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79870042240639839867750521385857910500738434716519735368522567606103108712929016289433036664414613759765625 : Int) * (2401467883121887587225 : Int) * (5268007933845137524245144473104528299825468546241120856758789893361041231904824278650738475357816105409662389759598184206004200208330258863875921 : Int) = (191805341264485099552936267486332896608969782703029353411585882659917522339026351583448062786964859042157485333129992812744140625 : Int) * 3993668538156988585522783868317820306425812821500789315389271866103157810676687909303273496801412787575083041643811220601 * 1319089925343738044263321 := rfl
  have hBridge15 : (q11EdgeS001G007082F03LogP5 * (q11EdgeS001G007082F03LogY ^ 2)) = N3.frac (191805341264485099552936267486332896608969782703029353411585882659917522339026351583448062786964859042157485333129992812744140625) (5268007933845137524245144473104528299825468546241120856758789893361041231904824278650738475357816105409662389759598184206004200208330258863875921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5268007933845137524245144473104528299825468546241120856758789893361041231904824278650738475357816105409662389759598184206004200208330258863875921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5268007933845137524245144473104528299825468546241120856758789893361041231904824278650738475357816105409662389759598184206004200208330258863875921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (191805341264485099552936267486332896608969782703029353411585882659917522339026351583448062786964859042157485333129992812744140625 : Int) * 5268007933845137524245144473104528299825468546241120856758789893361041231904824278650738475357816105409662389759598184206004200208330258863875921 = (191805341264485099552936267486332896608969782703029353411585882659917522339026351583448062786964859042157485333129992812744140625 : Int) * 5268007933845137524245144473104528299825468546241120856758789893361041231904824278650738475357816105409662389759598184206004200208330258863875921 := rfl
  have hBridge19 : (q11EdgeS001G007082F03LogP5 * (q11EdgeS001G007082F03LogY ^ 2)) = q11EdgeS001G007082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F03LogY ^ 2) 5 q11EdgeS001G007082F03LogP5 q11EdgeS001G007082F03LogP6 q11EdgeS001G007082F03LogP5_exact hBridge19
def q11EdgeS001G007082F03LogPositive : QI := ⟨((3904501612837 : Rat) / 1099511627776), ((3904501612839 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G007082F03LogPositive_exact : logPos q11EdgeS001G007082F03LogArgument q11EdgeS001G007082F03LogK = q11EdgeS001G007082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G007082F03LogArgument q11EdgeS001G007082F03LogK q11EdgeS001G007082F03LogDown q11EdgeS001G007082F03LogUp q11EdgeS001G007082F03LogY q11EdgeS001G007082F03LogH0 q11EdgeS001G007082F03LogP6 q11EdgeS001G007082F03LogPositive
    q11EdgeS001G007082F03LogDown_exact q11EdgeS001G007082F03LogUp_exact q11EdgeS001G007082F03LogY_exact q11EdgeS001G007082F03LogH0_exact q11EdgeS001G007082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082F03LogDown = N3.frac (598760587973) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G007082F03LogUp = N3.frac (1197521175947) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G007082F03LogY = N3.frac (49004774085) (1148516401861) := rfl
  have hBridge7 : q11EdgeS001G007082F03LogH0 = N3.frac (307699295394766974922741671113743125157504958598422950552763632789831119612529531434918450755151741409687613300601954181052) (307512477438088121085254357860472163594787587255560777284973933689943151422104969016352059253708784643281394206573463986277) := rfl
  have hBridge8 : q11EdgeS001G007082F03LogP6 = N3.frac (191805341264485099552936267486332896608969782703029353411585882659917522339026351583448062786964859042157485333129992812744140625) (5268007933845137524245144473104528299825468546241120856758789893361041231904824278650738475357816105409662389759598184206004200208330258863875921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (598760587973 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 598760587972 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G007082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1148516401861 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1148516401860 rfl
  have hInt15 : (0 : Int) * 1148516401861 ≤ (49004774085 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49004774085 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G007082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1148516401861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (307512477438088121085254357860472163594787587255560777284973933689943151422104969016352059253708784643281394206573463986277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (353183124114554912223882421513879551610435194929342243791138642942748715072955084233309555566087482258028879282261285811481725921261497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49004774085 : Int) * (307699295394766974922741671113743125157504958598422950552763632789831119612529531434918450755151741409687613300601954181052 : Int) * (353183124114554912223882421513879551610435194929342243791138642942748715072955084233309555566087482258028879282261285811481725921261497 : Int) = (15078734456934236497307815921744352187065410538382994929117307697269572301914622423359084559654408737676080920218839959151974447637420 : Int) * 1148516401861 * 307512477438088121085254357860472163594787587255560777284973933689943151422104969016352059253708784643281394206573463986277 := rfl
  have hBridge21 : (q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogH0) = N3.frac (15078734456934236497307815921744352187065410538382994929117307697269572301914622423359084559654408737676080920218839959151974447637420) (353183124114554912223882421513879551610435194929342243791138642942748715072955084233309555566087482258028879282261285811481725921261497) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (353183124114554912223882421513879551610435194929342243791138642942748715072955084233309555566087482258028879282261285811481725921261497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (353183124114554912223882421513879551610435194929342243791138642942748715072955084233309555566087482258028879282261285811481725921261497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (15078734456934236497307815921744352187065410538382994929117307697269572301914622423359084559654408737676080920218839959151974447637420 : Int) * (353183124114554912223882421513879551610435194929342243791138642942748715072955084233309555566087482258028879282261285811481725921261497 : Int) = (30157468913868472994615631843488704374130821076765989858234615394539144603829244846718169119308817475352161840437679918303948895274840 : Int) * 1 * 353183124114554912223882421513879551610435194929342243791138642942748715072955084233309555566087482258028879282261285811481725921261497 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogH0)) = N3.frac (30157468913868472994615631843488704374130821076765989858234615394539144603829244846718169119308817475352161840437679918303948895274840) (353183124114554912223882421513879551610435194929342243791138642942748715072955084233309555566087482258028879282261285811481725921261497) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1148516401861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5268007933845137524245144473104528299825468546241120856758789893361041231904824278650738475357816105409662389759598184206004200208330258863875921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6050393517155018271736746980350123531061194929017282622924246951107514967463791655723420993628471967888021745269472279313429023215524535509109474579277488981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49004774085 : Int) * (191805341264485099552936267486332896608969782703029353411585882659917522339026351583448062786964859042157485333129992812744140625 : Int) * (6050393517155018271736746980350123531061194929017282622924246951107514967463791655723420993628471967888021745269472279313429023215524535509109474579277488981 : Int) = (9399377416962420537440376286570874423426226785953494109058390201324577066956927138208654342206108400194797059741736263726200320235595703125 : Int) * 1148516401861 * 5268007933845137524245144473104528299825468546241120856758789893361041231904824278650738475357816105409662389759598184206004200208330258863875921 := rfl
  have hBridge31 : (q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogP6) = N3.frac (9399377416962420537440376286570874423426226785953494109058390201324577066956927138208654342206108400194797059741736263726200320235595703125) (6050393517155018271736746980350123531061194929017282622924246951107514967463791655723420993628471967888021745269472279313429023215524535509109474579277488981) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1148516401861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1148516401861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1319089925343738044263321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (49004774085 : Int) * (49004774085 : Int) * (1319089925343738044263321 : Int) = (2401467883121887587225 : Int) * 1148516401861 * 1148516401861 := rfl
  have hBridge36 : (q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogY) = N3.frac (2401467883121887587225) (1319089925343738044263321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G007082F03LogY ^ 2) = (q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogY) := pow_two q11EdgeS001G007082F03LogY
  have hBridge38 : (q11EdgeS001G007082F03LogY ^ 2) = N3.frac (2401467883121887587225) (1319089925343738044263321) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1319089925343738044263321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1319089925343738044263321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1319089925343738044263321 - (2401467883121887587225 : Int) * 1) * (1319089925343738044263321 : Int) = (1316688457460616156676096 : Int) * 1 * 1319089925343738044263321 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G007082F03LogY ^ 2)) = N3.frac (1316688457460616156676096) (1319089925343738044263321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (6050393517155018271736746980350123531061194929017282622924246951107514967463791655723420993628471967888021745269472279313429023215524535509109474579277488981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1319089925343738044263321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6039378479110579894160221674459349626265047938644935601342146487581811262619493317393842239582277711870937639493776945489134963795902383487489706329957728256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1316688457460616156676096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (9399377416962420537440376286570874423426226785953494109058390201324577066956927138208654342206108400194797059741736263726200320235595703125 : Int) * 1319089925343738044263321 * (6039378479110579894160221674459349626265047938644935601342146487581811262619493317393842239582277711870937639493776945489134963795902383487489706329957728256 : Int) = (9399377416962420537440376286570874423426226785953494109058390201324577066956927138208654342206108400194797059741736263726200320235595703125 : Int) * 6050393517155018271736746980350123531061194929017282622924246951107514967463791655723420993628471967888021745269472279313429023215524535509109474579277488981 * (1316688457460616156676096 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogP6) / ((1 : Rat) - (q11EdgeS001G007082F03LogY ^ 2))) = N3.frac (9399377416962420537440376286570874423426226785953494109058390201324577066956927138208654342206108400194797059741736263726200320235595703125) (6039378479110579894160221674459349626265047938644935601342146487581811262619493317393842239582277711870937639493776945489134963795902383487489706329957728256) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6039378479110579894160221674459349626265047938644935601342146487581811262619493317393842239582277711870937639493776945489134963795902383487489706329957728256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3019689239555289947080110837229674813132523969322467800671073243790905631309746658696921119791138855935468819746888472744567481897951191743744853164978864128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (9399377416962420537440376286570874423426226785953494109058390201324577066956927138208654342206108400194797059741736263726200320235595703125 : Int) * (3019689239555289947080110837229674813132523969322467800671073243790905631309746658696921119791138855935468819746888472744567481897951191743744853164978864128 : Int) = (9399377416962420537440376286570874423426226785953494109058390201324577066956927138208654342206108400194797059741736263726200320235595703125 : Int) * 1 * 6039378479110579894160221674459349626265047938644935601342146487581811262619493317393842239582277711870937639493776945489134963795902383487489706329957728256 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogP6) / ((1 : Rat) - (q11EdgeS001G007082F03LogY ^ 2)))) = N3.frac (9399377416962420537440376286570874423426226785953494109058390201324577066956927138208654342206108400194797059741736263726200320235595703125) (3019689239555289947080110837229674813132523969322467800671073243790905631309746658696921119791138855935468819746888472744567481897951191743744853164978864128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS001G007082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G007082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G007082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G007082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1197521175947 : Int) * 549755813888 - (598760587973 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS001G007082F03LogUp - q11EdgeS001G007082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1197521175946 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (598760587973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1197521175946 : Int) = (1 : Int) * 1099511627776 * (598760587973 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G007082F03LogUp - q11EdgeS001G007082F03LogDown) / q11EdgeS001G007082F03LogDown) = N3.frac (1) (1197521175946) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (353183124114554912223882421513879551610435194929342243791138642942748715072955084233309555566087482258028879282261285811481725921261497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3019689239555289947080110837229674813132523969322467800671073243790905631309746658696921119791138855935468819746888472744567481897951191743744853164978864128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (232516071445757325925168534466684960611204345637830020651672639771899733610850492719662926223917691907031099120510412401331696106142241764268353693703372537856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((30157468913868472994615631843488704374130821076765989858234615394539144603829244846718169119308817475352161840437679918303948895274840 : Int) * 3019689239555289947080110837229674813132523969322467800671073243790905631309746658696921119791138855935468819746888472744567481897951191743744853164978864128 - (9399377416962420537440376286570874423426226785953494109058390201324577066956927138208654342206108400194797059741736263726200320235595703125 : Int) * 353183124114554912223882421513879551610435194929342243791138642942748715072955084233309555566087482258028879282261285811481725921261497) * (232516071445757325925168534466684960611204345637830020651672639771899733610850492719662926223917691907031099120510412401331696106142241764268353693703372537856 : Int) = (19853995612558980793453719305515462524256062126441646123456871108869145953943874196722993225974832951482002478425013569670375010449505839247300340166519971695 : Int) * 353183124114554912223882421513879551610435194929342243791138642942748715072955084233309555566087482258028879282261285811481725921261497 * 3019689239555289947080110837229674813132523969322467800671073243790905631309746658696921119791138855935468819746888472744567481897951191743744853164978864128 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogP6) / ((1 : Rat) - (q11EdgeS001G007082F03LogY ^ 2))))) = N3.frac (19853995612558980793453719305515462524256062126441646123456871108869145953943874196722993225974832951482002478425013569670375010449505839247300340166519971695) (232516071445757325925168534466684960611204345637830020651672639771899733610850492719662926223917691907031099120510412401331696106142241764268353693703372537856) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G007082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (232516071445757325925168534466684960611204345637830020651672639771899733610850492719662926223917691907031099120510412401331696106142241764268353693703372537856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (22174460548949940292851308294933792172546801151068689408461822488012288437924432060209553358451623144820318138171235313542527781118606735636554116602265600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((19853995612558980793453719305515462524256062126441646123456871108869145953943874196722993225974832951482002478425013569670375010449505839247300340166519971695 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 232516071445757325925168534466684960611204345637830020651672639771899733610850492719662926223917691907031099120510412401331696106142241764268353693703372537856) * (22174460548949940292851308294933792172546801151068689408461822488012288437924432060209553358451623144820318138171235313542527781118606735636554116602265600000000000000000000 : Int) = (78744248619085928515521082376709741459245166948126213128056417416131166954789442018612404023308814216689617368788853085246070788246787683789027134405919889967565262988185151 : Int) * 232516071445757325925168534466684960611204345637830020651672639771899733610850492719662926223917691907031099120510412401331696106142241764268353693703372537856 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogP6) / ((1 : Rat) - (q11EdgeS001G007082F03LogY ^ 2))))) + ((q11EdgeS001G007082F03LogK : Rat) * L2.lo)) = N3.frac (78744248619085928515521082376709741459245166948126213128056417416131166954789442018612404023308814216689617368788853085246070788246787683789027134405919889967565262988185151) (22174460548949940292851308294933792172546801151068689408461822488012288437924432060209553358451623144820318138171235313542527781118606735636554116602265600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (353183124114554912223882421513879551610435194929342243791138642942748715072955084233309555566087482258028879282261285811481725921261497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3019689239555289947080110837229674813132523969322467800671073243790905631309746658696921119791138855935468819746888472744567481897951191743744853164978864128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (232516071445757325925168534466684960611204345637830020651672639771899733610850492719662926223917691907031099120510412401331696106142241764268353693703372537856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((30157468913868472994615631843488704374130821076765989858234615394539144603829244846718169119308817475352161840437679918303948895274840 : Int) * 3019689239555289947080110837229674813132523969322467800671073243790905631309746658696921119791138855935468819746888472744567481897951191743744853164978864128 + (9399377416962420537440376286570874423426226785953494109058390201324577066956927138208654342206108400194797059741736263726200320235595703125 : Int) * 353183124114554912223882421513879551610435194929342243791138642942748715072955084233309555566087482258028879282261285811481725921261497) * (232516071445757325925168534466684960611204345637830020651672639771899733610850492719662926223917691907031099120510412401331696106142241764268353693703372537856 : Int) = (19853995612558982240957841517728225290074010258356307331095796145707238748935965200707861537341612235614771178165707199669122210676890453082149656448258252945 : Int) * 353183124114554912223882421513879551610435194929342243791138642942748715072955084233309555566087482258028879282261285811481725921261497 * 3019689239555289947080110837229674813132523969322467800671073243790905631309746658696921119791138855935468819746888472744567481897951191743744853164978864128 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogP6) / ((1 : Rat) - (q11EdgeS001G007082F03LogY ^ 2))))) = N3.frac (19853995612558982240957841517728225290074010258356307331095796145707238748935965200707861537341612235614771178165707199669122210676890453082149656448258252945) (232516071445757325925168534466684960611204345637830020651672639771899733610850492719662926223917691907031099120510412401331696106142241764268353693703372537856) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (232516071445757325925168534466684960611204345637830020651672639771899733610850492719662926223917691907031099120510412401331696106142241764268353693703372537856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1197521175946 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (232516071445757325925168534466684960611204345637830020651672639771899733610850492719662926223917691907031099120510412401331696106142241764268353693703372537856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((19853995612558982240957841517728225290074010258356307331095796145707238748935965200707861537341612235614771178165707199669122210676890453082149656448258252945 : Int) * 1197521175946 + (1 : Int) * 232516071445757325925168534466684960611204345637830020651672639771899733610850492719662926223917691907031099120510412401331696106142241764268353693703372537856) * (232516071445757325925168534466684960611204345637830020651672639771899733610850492719662926223917691907031099120510412401331696106142241764268353693703372537856 : Int) = (19853995612753146716806945172844734170784589392340302632798056621595136288269203847950660172971562926814853162546278626221550265139254975851231717335170523281 : Int) * 232516071445757325925168534466684960611204345637830020651672639771899733610850492719662926223917691907031099120510412401331696106142241764268353693703372537856 * 1197521175946 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogP6) / ((1 : Rat) - (q11EdgeS001G007082F03LogY ^ 2))))) + ((q11EdgeS001G007082F03LogUp - q11EdgeS001G007082F03LogDown) / q11EdgeS001G007082F03LogDown)) = N3.frac (19853995612753146716806945172844734170784589392340302632798056621595136288269203847950660172971562926814853162546278626221550265139254975851231717335170523281) (232516071445757325925168534466684960611204345637830020651672639771899733610850492719662926223917691907031099120510412401331696106142241764268353693703372537856) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G007082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (232516071445757325925168534466684960611204345637830020651672639771899733610850492719662926223917691907031099120510412401331696106142241764268353693703372537856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (22174460548949940292851308294933792172546801151068689408461822488012288437924432060209553358451623144820318138171235313542527781118606735636554116602265600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((19853995612753146716806945172844734170784589392340302632798056621595136288269203847950660172971562926814853162546278626221550265139254975851231717335170523281 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 232516071445757325925168534466684960611204345637830020651672639771899733610850492719662926223917691907031099120510412401331696106142241764268353693703372537856) * (22174460548949940292851308294933792172546801151068689408461822488012288437924432060209553358451623144820318138171235313542527781118606735636554116602265600000000000000000000 : Int) = (78744248619104445621054282280632590949997803851720428646282774613026302876037276496045338366174851818058632615679956211398713109861272585084745313889272718985904588746977729 : Int) * 232516071445757325925168534466684960611204345637830020651672639771899733610850492719662926223917691907031099120510412401331696106142241764268353693703372537856 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogP6) / ((1 : Rat) - (q11EdgeS001G007082F03LogY ^ 2))))) + ((q11EdgeS001G007082F03LogUp - q11EdgeS001G007082F03LogDown) / q11EdgeS001G007082F03LogDown)) + ((q11EdgeS001G007082F03LogK : Rat) * L2.hi)) = N3.frac (78744248619104445621054282280632590949997803851720428646282774613026302876037276496045338366174851818058632615679956211398713109861272585084745313889272718985904588746977729) (22174460548949940292851308294933792172546801151068689408461822488012288437924432060209553358451623144820318138171235313542527781118606735636554116602265600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (22174460548949940292851308294933792172546801151068689408461822488012288437924432060209553358451623144820318138171235313542527781118606735636554116602265600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3904501612837 : Int) * 22174460548949940292851308294933792172546801151068689408461822488012288437924432060209553358451623144820318138171235313542527781118606735636554116602265600000000000000000000 ≤ (78744248619085928515521082376709741459245166948126213128056417416131166954789442018612404023308814216689617368788853085246070788246787683789027134405919889967565262988185151 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3739183104175225867006649089215787182300868013006868588919034635768057407863856223073210929321386258600657995577872525870020122684759791507919300648986951652981232082354176 rfl
  have hInt114 : (78744248619085928515521082376709741459245166948126213128056417416131166954789442018612404023308814216689617368788853085246070788246787683789027134405919889967565262988185151 : Int) * 1099511627776 < ((3904501612837 : Int)+1) * 22174460548949940292851308294933792172546801151068689408461822488012288437924432060209553358451623144820318138171235313542527781118606735636554116602265600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18435277444774714425844659205718004990245933138061820819542787852244231030060575837136342429130236886219660142593362787672507658433846944128634815953278648347018767917645823 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogP6) / ((1 : Rat) - (q11EdgeS001G007082F03LogY ^ 2))))) + ((q11EdgeS001G007082F03LogK : Rat) * L2.lo))) = N3.frac (3904501612837) 1099511627776 := root129_rdn_cert (3904501612837 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (22174460548949940292851308294933792172546801151068689408461822488012288437924432060209553358451623144820318138171235313542527781118606735636554116602265600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3904501612839 : Int)-1) * 22174460548949940292851308294933792172546801151068689408461822488012288437924432060209553358451623144820318138171235313542527781118606735636554116602265600000000000000000000 < (78744248619104445621054282280632590949997803851720428646282774613026302876037276496045338366174851818058632615679956211398713109861272585084745313889272718985904588746977729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1924495401733888346374392291966456244918356284759577165440642095731600367239401359633553759338323273179661505780672494177494504995940118567960912135601573017335013209800703 rfl
  have hInt118 : (78744248619104445621054282280632590949997803851720428646282774613026302876037276496045338366174851818058632615679956211398713109861272585084745313889272718985904588746977729 : Int) * 1099511627776 ≤ (3904501612839 : Int) * 22174460548949940292851308294933792172546801151068689408461822488012288437924432060209553358451623144820318138171235313542527781118606735636554116602265600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20249965147216051946476916002967335927628444866309112243021180392280688070685030700575999599113299871640656632390562819365033276122666617068593204466664026982664986790199296 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogP6) / ((1 : Rat) - (q11EdgeS001G007082F03LogY ^ 2))))) + ((q11EdgeS001G007082F03LogUp - q11EdgeS001G007082F03LogDown) / q11EdgeS001G007082F03LogDown)) + ((q11EdgeS001G007082F03LogK : Rat) * L2.hi))) = N3.frac (3904501612839) 1099511627776 := root129_rup_cert (3904501612839 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G007082F03LogPositive.lo = N3.frac (3904501612837) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G007082F03LogPositive.hi = N3.frac (3904501612839) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3904501612837 : Int) * 1099511627776 = (3904501612837 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogP6) / ((1 : Rat) - (q11EdgeS001G007082F03LogY ^ 2))))) + ((q11EdgeS001G007082F03LogK : Rat) * L2.lo))) = q11EdgeS001G007082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3904501612839 : Int) * 1099511627776 = (3904501612839 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G007082F03LogY * q11EdgeS001G007082F03LogP6) / ((1 : Rat) - (q11EdgeS001G007082F03LogY ^ 2))))) + ((q11EdgeS001G007082F03LogUp - q11EdgeS001G007082F03LogDown) / q11EdgeS001G007082F03LogDown)) + ((q11EdgeS001G007082F03LogK : Rat) * L2.hi))) = q11EdgeS001G007082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G007082F03LogValue : QI := ⟨((3904501612837 : Rat) / 1099511627776), ((3904501612839 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G007082F03LogValue_exact : logI q11EdgeS001G007082F03LogArgument = q11EdgeS001G007082F03LogValue := by
  refine q11LogI082_exact q11EdgeS001G007082F03LogArgument q11EdgeS001G007082F03LogK q11EdgeS001G007082F03LogPositive q11EdgeS001G007082F03LogValue q11EdgeS001G007082F03LogK_exact q11EdgeS001G007082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082F03LogArgument = N3.frac (873627890026104431386630464338176479615997081) (25066467579220602928519400240028702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25066467579220602928519400240028702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25066467579220602928519400240028702024999999 rfl
  have hInt7 : (0 : Int) * 25066467579220602928519400240028702025000000 < (873627890026104431386630464338176479615997081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 873627890026104431386630464338176479615997080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G007082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G007082F03LogPositive.lo = N3.frac (3904501612837) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G007082F03LogPositive.hi = N3.frac (3904501612839) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G007082F03LogValue.lo = N3.frac (3904501612837) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G007082F03LogValue.hi = N3.frac (3904501612839) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3904501612837 : Int) * 1099511627776 = (3904501612837 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G007082F03LogPositive.lo = q11EdgeS001G007082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3904501612839 : Int) * 1099511627776 = (3904501612839 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G007082F03LogPositive.hi = q11EdgeS001G007082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G007082F03AtanMagnitude : Rat := ((29554250530115688541509 : Rat) / 417331557950000000000)
def q11EdgeS001G007082F03AtanReduced : Rat := ((417331557950000000000 : Rat) / 29554250530115688541509)
def q11EdgeS001G007082F03AtanRatio : Rat := ((417331557950000000000 : Rat) / 29554250530115688541509)
def q11EdgeS001G007082F03AtanDown : Rat := ((7763027185 : Rat) / 549755813888)
def q11EdgeS001G007082F03AtanUp : Rat := ((15526054371 : Rat) / 1099511627776)
def q11EdgeS001G007082F03AtanIndex : Nat := 0
theorem q11EdgeS001G007082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G007082F03AtanArgument = q11EdgeS001G007082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G007082F03AtanArgument = N3.frac (29554250530115688541509) (417331557950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (417331557950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417331557949999999999 rfl
  have hInt5 : (0 : Int) * 417331557950000000000 ≤ (29554250530115688541509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29554250530115688541509 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G007082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G007082F03AtanMagnitude = N3.frac (29554250530115688541509) (417331557950000000000) := rfl
  have hInt8 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29554250530115688541509 : Int) * 417331557950000000000 = (29554250530115688541509 : Int) * 417331557950000000000 := rfl
  have hBridge11 : q11EdgeS001G007082F03AtanArgument = q11EdgeS001G007082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G007082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G007082F03AtanMagnitude = q11EdgeS001G007082F03AtanReduced := by
  have hBridge1 : q11EdgeS001G007082F03AtanMagnitude = N3.frac (29554250530115688541509) (417331557950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (417331557950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417331557949999999999 rfl
  have hInt5 : (1 : Int) * 417331557950000000000 < (29554250530115688541509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29136918972165688541508 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G007082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29554250530115688541509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29554250530115688541509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 417331557950000000000 * (29554250530115688541509 : Int) = (417331557950000000000 : Int) * 1 * (29554250530115688541509 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G007082F03AtanMagnitude) = N3.frac (417331557950000000000) (29554250530115688541509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G007082F03AtanReduced = N3.frac (417331557950000000000) (29554250530115688541509) := rfl
  have hInt14 : (29554250530115688541509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29554250530115688541509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (417331557950000000000 : Int) * 29554250530115688541509 = (417331557950000000000 : Int) * 29554250530115688541509 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G007082F03AtanMagnitude) = q11EdgeS001G007082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G007082F03AtanIndex_exact : atIdx q11EdgeS001G007082F03AtanReduced = q11EdgeS001G007082F03AtanIndex := by
  have hBridge1 : q11EdgeS001G007082F03AtanReduced = N3.frac (417331557950000000000) (29554250530115688541509) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29554250530115688541509 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29554250530115688541508 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (417331557950000000000 : Int) * 8 < (1 : Int) * 29554250530115688541509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26215598066515688541508 rfl
  have hBridge13 : q11EdgeS001G007082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G007082F03AtanIndex]
theorem q11EdgeS001G007082F03AtanRatio_exact : (q11EdgeS001G007082F03AtanReduced - (q11EdgeS001G007082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G007082F03AtanReduced * ((q11EdgeS001G007082F03AtanIndex : Rat) / 4)) = q11EdgeS001G007082F03AtanRatio := by
  have hBridge1 : q11EdgeS001G007082F03AtanReduced = N3.frac (417331557950000000000) (29554250530115688541509) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G007082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G007082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G007082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G007082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29554250530115688541509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29554250530115688541509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((417331557950000000000 : Int) * 1 - (0 : Int) * 29554250530115688541509) * (29554250530115688541509 : Int) = (417331557950000000000 : Int) * 29554250530115688541509 * 1 := rfl
  have hBridge16 : (q11EdgeS001G007082F03AtanReduced - ((q11EdgeS001G007082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (417331557950000000000) (29554250530115688541509) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29554250530115688541509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (417331557950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29554250530115688541509 * 1 := rfl
  have hBridge22 : (q11EdgeS001G007082F03AtanReduced * ((q11EdgeS001G007082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G007082F03AtanReduced * ((q11EdgeS001G007082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29554250530115688541509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29554250530115688541509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (417331557950000000000 : Int) * 1 * (29554250530115688541509 : Int) = (417331557950000000000 : Int) * 29554250530115688541509 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G007082F03AtanReduced - ((q11EdgeS001G007082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G007082F03AtanReduced * ((q11EdgeS001G007082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (417331557950000000000) (29554250530115688541509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G007082F03AtanRatio = N3.frac (417331557950000000000) (29554250530115688541509) := rfl
  have hInt35 : (29554250530115688541509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29554250530115688541509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (417331557950000000000 : Int) * 29554250530115688541509 = (417331557950000000000 : Int) * 29554250530115688541509 := rfl
  have hBridge38 : ((q11EdgeS001G007082F03AtanReduced - ((q11EdgeS001G007082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G007082F03AtanReduced * ((q11EdgeS001G007082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G007082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G007082F03AtanDown_exact : rdn q11EdgeS001G007082F03AtanRatio = q11EdgeS001G007082F03AtanDown := by
  have hBridge1 : q11EdgeS001G007082F03AtanRatio = N3.frac (417331557950000000000) (29554250530115688541509) := rfl
  have hInt2 : 0 < (29554250530115688541509 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (15526054370 : Int) * 29554250530115688541509 ≤ (417331557950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8721070933745264155670 rfl
  have hInt4 : (417331557950000000000 : Int) * 1099511627776 < ((15526054370 : Int)+1) * 29554250530115688541509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20833179596370424385838 rfl
  have hBridge5 : (rdn q11EdgeS001G007082F03AtanRatio) = N3.frac (15526054370) 1099511627776 := root129_rdn_cert (15526054370 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G007082F03AtanDown = N3.frac (7763027185) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15526054370 : Int) * 549755813888 = (7763027185 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G007082F03AtanRatio) = q11EdgeS001G007082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G007082F03AtanUp_exact : rup q11EdgeS001G007082F03AtanRatio = q11EdgeS001G007082F03AtanUp := by
  have hBridge1 : q11EdgeS001G007082F03AtanRatio = N3.frac (417331557950000000000) (29554250530115688541509) := rfl
  have hInt2 : 0 < (29554250530115688541509 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((15526054371 : Int)-1) * 29554250530115688541509 < (417331557950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8721070933745264155669 rfl
  have hInt4 : (417331557950000000000 : Int) * 1099511627776 ≤ (15526054371 : Int) * 29554250530115688541509 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20833179596370424385839 rfl
  have hBridge5 : (rup q11EdgeS001G007082F03AtanRatio) = N3.frac (15526054371) 1099511627776 := root129_rup_cert (15526054371 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G007082F03AtanUp = N3.frac (15526054371) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15526054371 : Int) * 1099511627776 = (15526054371 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G007082F03AtanRatio) = q11EdgeS001G007082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G007082F03AtanH0 : Rat := ((1747441639072534576796501919238637071358293470750282459948813705369273097173795548198363346017596357644758167028896884257 : Rat) / (693 * 2 ^ 390))
def q11EdgeS001G007082F03AtanH1 : Rat := ((1927163992679108190179954423257876552794477482943482284072271719058984134718457552492387024542911 : Rat) / (693 * 2 ^ 312))
def q11EdgeS001G007082F03AtanH2 : Rat := ((19128916419875452139034495624652337763948148338775619199421245463990449637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G007082F03AtanH3 : Rat := ((9041639142951617341208553926335734940445492762239 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G007082F03AtanH4 : Rat := ((3324003622620554789223959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G007082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G007082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G007082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G007082F03AtanP1 : Rat := ((60264591075049024225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G007082F03AtanP2 : Rat := ((3631820937442878505369789987124636850625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G007082F03AtanP3 : Rat := ((218870203652796276503814495833190667153323028471883331390625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G007082F03AtanP4 : Rat := ((13190123321648468825894681775583012183703434539973055719010213728283718562890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G007082F03AtanP5 : Rat := ((794897388208612304265926610129391295673299842719978562932501044660875754268103655458835701650390625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G007082F03AtanP6 : Rat := ((47904166047016516538210996571950820518384302375373453205875297124562368973375642533613709279500030069314413496337890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G007082F03AtanH6_exact : hsum (-q11EdgeS001G007082F03AtanDown ^ 2) 6 0 = q11EdgeS001G007082F03AtanH6 := by
  have hBridge1 : q11EdgeS001G007082F03AtanDown = N3.frac (7763027185) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7763027185 : Int) * (7763027185 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60264591075049024225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G007082F03AtanDown * q11EdgeS001G007082F03AtanDown) = N3.frac (60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F03AtanDown ^ 2) = (q11EdgeS001G007082F03AtanDown * q11EdgeS001G007082F03AtanDown) := pow_two q11EdgeS001G007082F03AtanDown
  have hBridge8 : (q11EdgeS001G007082F03AtanDown ^ 2) = N3.frac (60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082F03AtanDown ^ 2)) = N3.frac (-60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G007082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G007082F03AtanH5_exact : hsum (-q11EdgeS001G007082F03AtanDown ^ 2) 5 1 = q11EdgeS001G007082F03AtanH5 := by
  have hBridge1 : q11EdgeS001G007082F03AtanDown = N3.frac (7763027185) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7763027185 : Int) * (7763027185 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60264591075049024225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G007082F03AtanDown * q11EdgeS001G007082F03AtanDown) = N3.frac (60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F03AtanDown ^ 2) = (q11EdgeS001G007082F03AtanDown * q11EdgeS001G007082F03AtanDown) := pow_two q11EdgeS001G007082F03AtanDown
  have hBridge8 : (q11EdgeS001G007082F03AtanDown ^ 2) = N3.frac (60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082F03AtanDown ^ 2)) = N3.frac (-60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-60264591075049024225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G007082F03AtanDown ^ 2)) * q11EdgeS001G007082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G007082F03AtanDown ^ 2)) * q11EdgeS001G007082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G007082F03AtanDown ^ 2)) * q11EdgeS001G007082F03AtanH6)) = q11EdgeS001G007082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082F03AtanDown ^ 2) 5 0 q11EdgeS001G007082F03AtanH6 q11EdgeS001G007082F03AtanH5 q11EdgeS001G007082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_94460f8c98b5fea7 : q11EdgeS001G007082F03AtanH4 = N3.frac (3324003622620554789223959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G007082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F03AtanH4_exact : hsum (-q11EdgeS001G007082F03AtanDown ^ 2) 4 2 = q11EdgeS001G007082F03AtanH4 := by
  have hBridge1 : q11EdgeS001G007082F03AtanDown = N3.frac (7763027185) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7763027185 : Int) * (7763027185 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60264591075049024225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G007082F03AtanDown * q11EdgeS001G007082F03AtanDown) = N3.frac (60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F03AtanDown ^ 2) = (q11EdgeS001G007082F03AtanDown * q11EdgeS001G007082F03AtanDown) := pow_two q11EdgeS001G007082F03AtanDown
  have hBridge8 : (q11EdgeS001G007082F03AtanDown ^ 2) = N3.frac (60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082F03AtanDown ^ 2)) = N3.frac (-60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082F03AtanH4 = N3.frac (3324003622620554789223959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_94460f8c98b5fea7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-60264591075049024225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-60264591075049024225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G007082F03AtanDown ^ 2)) * q11EdgeS001G007082F03AtanH5) = N3.frac (-60264591075049024225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-60264591075049024225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324003622620554789223959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G007082F03AtanDown ^ 2)) * q11EdgeS001G007082F03AtanH5)) = N3.frac (3324003622620554789223959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324003622620554789223959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324003622620554789223959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G007082F03AtanDown ^ 2)) * q11EdgeS001G007082F03AtanH5)) = q11EdgeS001G007082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082F03AtanDown ^ 2) 4 1 q11EdgeS001G007082F03AtanH5 q11EdgeS001G007082F03AtanH4 q11EdgeS001G007082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6f131f97148cc1dd : q11EdgeS001G007082F03AtanH3 = N3.frac (9041639142951617341208553926335734940445492762239) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G007082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F03AtanH3_exact : hsum (-q11EdgeS001G007082F03AtanDown ^ 2) 3 3 = q11EdgeS001G007082F03AtanH3 := by
  have hBridge1 : q11EdgeS001G007082F03AtanDown = N3.frac (7763027185) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7763027185 : Int) * (7763027185 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60264591075049024225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G007082F03AtanDown * q11EdgeS001G007082F03AtanDown) = N3.frac (60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F03AtanDown ^ 2) = (q11EdgeS001G007082F03AtanDown * q11EdgeS001G007082F03AtanDown) := pow_two q11EdgeS001G007082F03AtanDown
  have hBridge8 : (q11EdgeS001G007082F03AtanDown ^ 2) = N3.frac (60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082F03AtanDown ^ 2)) = N3.frac (-60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082F03AtanH3 = N3.frac (9041639142951617341208553926335734940445492762239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6f131f97148cc1dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082F03AtanH4 = N3.frac (3324003622620554789223959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_94460f8c98b5fea7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-60264591075049024225 : Int) * (3324003622620554789223959 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-200319719049209310963710870895177667941406775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082F03AtanDown ^ 2)) * q11EdgeS001G007082F03AtanH4) = N3.frac (-200319719049209310963710870895177667941406775) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-200319719049209310963710870895177667941406775 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9041639142951617341208553926335734940445492762239 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G007082F03AtanDown ^ 2)) * q11EdgeS001G007082F03AtanH4)) = N3.frac (9041639142951617341208553926335734940445492762239) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9041639142951617341208553926335734940445492762239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9041639142951617341208553926335734940445492762239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G007082F03AtanDown ^ 2)) * q11EdgeS001G007082F03AtanH4)) = q11EdgeS001G007082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082F03AtanDown ^ 2) 3 2 q11EdgeS001G007082F03AtanH4 q11EdgeS001G007082F03AtanH3 q11EdgeS001G007082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3d6868bff61c1123 : q11EdgeS001G007082F03AtanH2 = N3.frac (19128916419875452139034495624652337763948148338775619199421245463990449637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G007082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F03AtanH2_exact : hsum (-q11EdgeS001G007082F03AtanDown ^ 2) 2 4 = q11EdgeS001G007082F03AtanH2 := by
  have hBridge1 : q11EdgeS001G007082F03AtanDown = N3.frac (7763027185) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7763027185 : Int) * (7763027185 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60264591075049024225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G007082F03AtanDown * q11EdgeS001G007082F03AtanDown) = N3.frac (60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F03AtanDown ^ 2) = (q11EdgeS001G007082F03AtanDown * q11EdgeS001G007082F03AtanDown) := pow_two q11EdgeS001G007082F03AtanDown
  have hBridge8 : (q11EdgeS001G007082F03AtanDown ^ 2) = N3.frac (60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082F03AtanDown ^ 2)) = N3.frac (-60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082F03AtanH2 = N3.frac (19128916419875452139034495624652337763948148338775619199421245463990449637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3d6868bff61c1123
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082F03AtanH3 = N3.frac (9041639142951617341208553926335734940445492762239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6f131f97148cc1dd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-60264591075049024225 : Int) * (9041639142951617341208553926335734940445492762239 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-544890685598135946929525115915358049265146416138466297854336876239775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082F03AtanDown ^ 2)) * q11EdgeS001G007082F03AtanH3) = N3.frac (-544890685598135946929525115915358049265146416138466297854336876239775) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-544890685598135946929525115915358049265146416138466297854336876239775 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19128916419875452139034495624652337763948148338775619199421245463990449637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G007082F03AtanDown ^ 2)) * q11EdgeS001G007082F03AtanH3)) = N3.frac (19128916419875452139034495624652337763948148338775619199421245463990449637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19128916419875452139034495624652337763948148338775619199421245463990449637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19128916419875452139034495624652337763948148338775619199421245463990449637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G007082F03AtanDown ^ 2)) * q11EdgeS001G007082F03AtanH3)) = q11EdgeS001G007082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082F03AtanDown ^ 2) 2 3 q11EdgeS001G007082F03AtanH3 q11EdgeS001G007082F03AtanH2 q11EdgeS001G007082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_735781ca7f0a2959 : q11EdgeS001G007082F03AtanH1 = N3.frac (1927163992679108190179954423257876552794477482943482284072271719058984134718457552492387024542911) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G007082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F03AtanH1_exact : hsum (-q11EdgeS001G007082F03AtanDown ^ 2) 1 5 = q11EdgeS001G007082F03AtanH1 := by
  have hBridge1 : q11EdgeS001G007082F03AtanDown = N3.frac (7763027185) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7763027185 : Int) * (7763027185 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60264591075049024225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G007082F03AtanDown * q11EdgeS001G007082F03AtanDown) = N3.frac (60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F03AtanDown ^ 2) = (q11EdgeS001G007082F03AtanDown * q11EdgeS001G007082F03AtanDown) := pow_two q11EdgeS001G007082F03AtanDown
  have hBridge8 : (q11EdgeS001G007082F03AtanDown ^ 2) = N3.frac (60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082F03AtanDown ^ 2)) = N3.frac (-60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082F03AtanH1 = N3.frac (1927163992679108190179954423257876552794477482943482284072271719058984134718457552492387024542911) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_735781ca7f0a2959
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082F03AtanH2 = N3.frac (19128916419875452139034495624652337763948148338775619199421245463990449637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3d6868bff61c1123
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-60264591075049024225 : Int) * (19128916419875452139034495624652337763948148338775619199421245463990449637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-230559265150516981178444418555238116556675901778613809629106749346945966417318817395171091265 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082F03AtanDown ^ 2)) * q11EdgeS001G007082F03AtanH2) = N3.frac (-230559265150516981178444418555238116556675901778613809629106749346945966417318817395171091265) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-230559265150516981178444418555238116556675901778613809629106749346945966417318817395171091265 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1927163992679108190179954423257876552794477482943482284072271719058984134718457552492387024542911 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G007082F03AtanDown ^ 2)) * q11EdgeS001G007082F03AtanH2)) = N3.frac (1927163992679108190179954423257876552794477482943482284072271719058984134718457552492387024542911) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1927163992679108190179954423257876552794477482943482284072271719058984134718457552492387024542911 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1927163992679108190179954423257876552794477482943482284072271719058984134718457552492387024542911 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G007082F03AtanDown ^ 2)) * q11EdgeS001G007082F03AtanH2)) = q11EdgeS001G007082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082F03AtanDown ^ 2) 1 4 q11EdgeS001G007082F03AtanH2 q11EdgeS001G007082F03AtanH1 q11EdgeS001G007082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e56a3fad6c182035 : q11EdgeS001G007082F03AtanH0 = N3.frac (1747441639072534576796501919238637071358293470750282459948813705369273097173795548198363346017596357644758167028896884257) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G007082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F03AtanH0_exact : hsum (-q11EdgeS001G007082F03AtanDown ^ 2) 0 6 = q11EdgeS001G007082F03AtanH0 := by
  have hBridge1 : q11EdgeS001G007082F03AtanDown = N3.frac (7763027185) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7763027185 : Int) * (7763027185 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60264591075049024225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G007082F03AtanDown * q11EdgeS001G007082F03AtanDown) = N3.frac (60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F03AtanDown ^ 2) = (q11EdgeS001G007082F03AtanDown * q11EdgeS001G007082F03AtanDown) := pow_two q11EdgeS001G007082F03AtanDown
  have hBridge8 : (q11EdgeS001G007082F03AtanDown ^ 2) = N3.frac (60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082F03AtanDown ^ 2)) = N3.frac (-60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082F03AtanH0 = N3.frac (1747441639072534576796501919238637071358293470750282459948813705369273097173795548198363346017596357644758167028896884257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e56a3fad6c182035
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082F03AtanH1 = N3.frac (1927163992679108190179954423257876552794477482943482284072271719058984134718457552492387024542911) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_735781ca7f0a2959
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-60264591075049024225 : Int) * (1927163992679108190179954423257876552794477482943482284072271719058984134718457552492387024542911 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-116139749953365226498067282932488124603125373401030668029003695833154835648736839082190919059420856297397597191018975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082F03AtanDown ^ 2)) * q11EdgeS001G007082F03AtanH1) = N3.frac (-116139749953365226498067282932488124603125373401030668029003695833154835648736839082190919059420856297397597191018975) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-116139749953365226498067282932488124603125373401030668029003695833154835648736839082190919059420856297397597191018975 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1747441639072534576796501919238637071358293470750282459948813705369273097173795548198363346017596357644758167028896884257 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G007082F03AtanDown ^ 2)) * q11EdgeS001G007082F03AtanH1)) = N3.frac (1747441639072534576796501919238637071358293470750282459948813705369273097173795548198363346017596357644758167028896884257) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1747441639072534576796501919238637071358293470750282459948813705369273097173795548198363346017596357644758167028896884257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1747441639072534576796501919238637071358293470750282459948813705369273097173795548198363346017596357644758167028896884257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G007082F03AtanDown ^ 2)) * q11EdgeS001G007082F03AtanH1)) = q11EdgeS001G007082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082F03AtanDown ^ 2) 0 5 q11EdgeS001G007082F03AtanH1 q11EdgeS001G007082F03AtanH0 q11EdgeS001G007082F03AtanH1_exact hBridge33
theorem q11EdgeS001G007082F03AtanP0_exact : (q11EdgeS001G007082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G007082F03AtanP0 := by
  have hBridge1 : q11EdgeS001G007082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G007082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dc20034dd7ca9cee : q11EdgeS001G007082F03AtanP1 = N3.frac (60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G007082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F03AtanP1_exact : (q11EdgeS001G007082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G007082F03AtanP1 := by
  have hBridge1 : q11EdgeS001G007082F03AtanP1 = N3.frac (60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dc20034dd7ca9cee
  have hBridge2 : q11EdgeS001G007082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G007082F03AtanDown = N3.frac (7763027185) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7763027185 : Int) * (7763027185 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60264591075049024225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G007082F03AtanDown * q11EdgeS001G007082F03AtanDown) = N3.frac (60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F03AtanDown ^ 2) = (q11EdgeS001G007082F03AtanDown * q11EdgeS001G007082F03AtanDown) := pow_two q11EdgeS001G007082F03AtanDown
  have hBridge10 : (q11EdgeS001G007082F03AtanDown ^ 2) = N3.frac (60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (60264591075049024225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60264591075049024225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082F03AtanP0 * (q11EdgeS001G007082F03AtanDown ^ 2)) = N3.frac (60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60264591075049024225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (60264591075049024225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082F03AtanP0 * (q11EdgeS001G007082F03AtanDown ^ 2)) = q11EdgeS001G007082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F03AtanDown ^ 2) 0 q11EdgeS001G007082F03AtanP0 q11EdgeS001G007082F03AtanP1 q11EdgeS001G007082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c0dc16c1e0d4f9d9 : q11EdgeS001G007082F03AtanP2 = N3.frac (3631820937442878505369789987124636850625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G007082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F03AtanP2_exact : (q11EdgeS001G007082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G007082F03AtanP2 := by
  have hBridge1 : q11EdgeS001G007082F03AtanP2 = N3.frac (3631820937442878505369789987124636850625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c0dc16c1e0d4f9d9
  have hBridge2 : q11EdgeS001G007082F03AtanP1 = N3.frac (60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dc20034dd7ca9cee
  have hBridge3 : q11EdgeS001G007082F03AtanDown = N3.frac (7763027185) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7763027185 : Int) * (7763027185 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60264591075049024225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G007082F03AtanDown * q11EdgeS001G007082F03AtanDown) = N3.frac (60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F03AtanDown ^ 2) = (q11EdgeS001G007082F03AtanDown * q11EdgeS001G007082F03AtanDown) := pow_two q11EdgeS001G007082F03AtanDown
  have hBridge10 : (q11EdgeS001G007082F03AtanDown ^ 2) = N3.frac (60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60264591075049024225 : Int) * (60264591075049024225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3631820937442878505369789987124636850625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082F03AtanP1 * (q11EdgeS001G007082F03AtanDown ^ 2)) = N3.frac (3631820937442878505369789987124636850625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3631820937442878505369789987124636850625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3631820937442878505369789987124636850625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082F03AtanP1 * (q11EdgeS001G007082F03AtanDown ^ 2)) = q11EdgeS001G007082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F03AtanDown ^ 2) 1 q11EdgeS001G007082F03AtanP1 q11EdgeS001G007082F03AtanP2 q11EdgeS001G007082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_32360703be44f301 : q11EdgeS001G007082F03AtanP3 = N3.frac (218870203652796276503814495833190667153323028471883331390625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G007082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F03AtanP3_exact : (q11EdgeS001G007082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G007082F03AtanP3 := by
  have hBridge1 : q11EdgeS001G007082F03AtanP3 = N3.frac (218870203652796276503814495833190667153323028471883331390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_32360703be44f301
  have hBridge2 : q11EdgeS001G007082F03AtanP2 = N3.frac (3631820937442878505369789987124636850625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c0dc16c1e0d4f9d9
  have hBridge3 : q11EdgeS001G007082F03AtanDown = N3.frac (7763027185) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7763027185 : Int) * (7763027185 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60264591075049024225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G007082F03AtanDown * q11EdgeS001G007082F03AtanDown) = N3.frac (60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F03AtanDown ^ 2) = (q11EdgeS001G007082F03AtanDown * q11EdgeS001G007082F03AtanDown) := pow_two q11EdgeS001G007082F03AtanDown
  have hBridge10 : (q11EdgeS001G007082F03AtanDown ^ 2) = N3.frac (60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3631820937442878505369789987124636850625 : Int) * (60264591075049024225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (218870203652796276503814495833190667153323028471883331390625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082F03AtanP2 * (q11EdgeS001G007082F03AtanDown ^ 2)) = N3.frac (218870203652796276503814495833190667153323028471883331390625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (218870203652796276503814495833190667153323028471883331390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (218870203652796276503814495833190667153323028471883331390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082F03AtanP2 * (q11EdgeS001G007082F03AtanDown ^ 2)) = q11EdgeS001G007082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F03AtanDown ^ 2) 2 q11EdgeS001G007082F03AtanP2 q11EdgeS001G007082F03AtanP3 q11EdgeS001G007082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_55219c65f4c4b1a7 : q11EdgeS001G007082F03AtanP4 = N3.frac (13190123321648468825894681775583012183703434539973055719010213728283718562890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G007082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F03AtanP4_exact : (q11EdgeS001G007082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G007082F03AtanP4 := by
  have hBridge1 : q11EdgeS001G007082F03AtanP4 = N3.frac (13190123321648468825894681775583012183703434539973055719010213728283718562890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_55219c65f4c4b1a7
  have hBridge2 : q11EdgeS001G007082F03AtanP3 = N3.frac (218870203652796276503814495833190667153323028471883331390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_32360703be44f301
  have hBridge3 : q11EdgeS001G007082F03AtanDown = N3.frac (7763027185) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7763027185 : Int) * (7763027185 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60264591075049024225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G007082F03AtanDown * q11EdgeS001G007082F03AtanDown) = N3.frac (60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F03AtanDown ^ 2) = (q11EdgeS001G007082F03AtanDown * q11EdgeS001G007082F03AtanDown) := pow_two q11EdgeS001G007082F03AtanDown
  have hBridge10 : (q11EdgeS001G007082F03AtanDown ^ 2) = N3.frac (60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (218870203652796276503814495833190667153323028471883331390625 : Int) * (60264591075049024225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (13190123321648468825894681775583012183703434539973055719010213728283718562890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082F03AtanP3 * (q11EdgeS001G007082F03AtanDown ^ 2)) = N3.frac (13190123321648468825894681775583012183703434539973055719010213728283718562890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13190123321648468825894681775583012183703434539973055719010213728283718562890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (13190123321648468825894681775583012183703434539973055719010213728283718562890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082F03AtanP3 * (q11EdgeS001G007082F03AtanDown ^ 2)) = q11EdgeS001G007082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F03AtanDown ^ 2) 3 q11EdgeS001G007082F03AtanP3 q11EdgeS001G007082F03AtanP4 q11EdgeS001G007082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_66af7adac2394f1f : q11EdgeS001G007082F03AtanP5 = N3.frac (794897388208612304265926610129391295673299842719978562932501044660875754268103655458835701650390625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G007082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F03AtanP5_exact : (q11EdgeS001G007082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G007082F03AtanP5 := by
  have hBridge1 : q11EdgeS001G007082F03AtanP5 = N3.frac (794897388208612304265926610129391295673299842719978562932501044660875754268103655458835701650390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_66af7adac2394f1f
  have hBridge2 : q11EdgeS001G007082F03AtanP4 = N3.frac (13190123321648468825894681775583012183703434539973055719010213728283718562890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_55219c65f4c4b1a7
  have hBridge3 : q11EdgeS001G007082F03AtanDown = N3.frac (7763027185) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7763027185 : Int) * (7763027185 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60264591075049024225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G007082F03AtanDown * q11EdgeS001G007082F03AtanDown) = N3.frac (60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F03AtanDown ^ 2) = (q11EdgeS001G007082F03AtanDown * q11EdgeS001G007082F03AtanDown) := pow_two q11EdgeS001G007082F03AtanDown
  have hBridge10 : (q11EdgeS001G007082F03AtanDown ^ 2) = N3.frac (60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13190123321648468825894681775583012183703434539973055719010213728283718562890625 : Int) * (60264591075049024225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (794897388208612304265926610129391295673299842719978562932501044660875754268103655458835701650390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082F03AtanP4 * (q11EdgeS001G007082F03AtanDown ^ 2)) = N3.frac (794897388208612304265926610129391295673299842719978562932501044660875754268103655458835701650390625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (794897388208612304265926610129391295673299842719978562932501044660875754268103655458835701650390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (794897388208612304265926610129391295673299842719978562932501044660875754268103655458835701650390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082F03AtanP4 * (q11EdgeS001G007082F03AtanDown ^ 2)) = q11EdgeS001G007082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F03AtanDown ^ 2) 4 q11EdgeS001G007082F03AtanP4 q11EdgeS001G007082F03AtanP5 q11EdgeS001G007082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_46c1a23a8794903e : q11EdgeS001G007082F03AtanP6 = N3.frac (47904166047016516538210996571950820518384302375373453205875297124562368973375642533613709279500030069314413496337890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G007082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F03AtanP6_exact : (q11EdgeS001G007082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G007082F03AtanP6 := by
  have hBridge1 : q11EdgeS001G007082F03AtanP6 = N3.frac (47904166047016516538210996571950820518384302375373453205875297124562368973375642533613709279500030069314413496337890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_46c1a23a8794903e
  have hBridge2 : q11EdgeS001G007082F03AtanP5 = N3.frac (794897388208612304265926610129391295673299842719978562932501044660875754268103655458835701650390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_66af7adac2394f1f
  have hBridge3 : q11EdgeS001G007082F03AtanDown = N3.frac (7763027185) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7763027185 : Int) * (7763027185 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (60264591075049024225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G007082F03AtanDown * q11EdgeS001G007082F03AtanDown) = N3.frac (60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F03AtanDown ^ 2) = (q11EdgeS001G007082F03AtanDown * q11EdgeS001G007082F03AtanDown) := pow_two q11EdgeS001G007082F03AtanDown
  have hBridge10 : (q11EdgeS001G007082F03AtanDown ^ 2) = N3.frac (60264591075049024225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (794897388208612304265926610129391295673299842719978562932501044660875754268103655458835701650390625 : Int) * (60264591075049024225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (47904166047016516538210996571950820518384302375373453205875297124562368973375642533613709279500030069314413496337890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082F03AtanP5 * (q11EdgeS001G007082F03AtanDown ^ 2)) = N3.frac (47904166047016516538210996571950820518384302375373453205875297124562368973375642533613709279500030069314413496337890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47904166047016516538210996571950820518384302375373453205875297124562368973375642533613709279500030069314413496337890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (47904166047016516538210996571950820518384302375373453205875297124562368973375642533613709279500030069314413496337890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082F03AtanP5 * (q11EdgeS001G007082F03AtanDown ^ 2)) = q11EdgeS001G007082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F03AtanDown ^ 2) 5 q11EdgeS001G007082F03AtanP5 q11EdgeS001G007082F03AtanP6 q11EdgeS001G007082F03AtanP5_exact hBridge19
def q11EdgeS001G007082F03AtanSeries : QI := ⟨((53298722688833674771840730901701246086498282998175689926877792448075276477539556315804091096089645001560201870599170831933618371313767585684658230787233115 : Rat) / (9009 * 2 ^ 507)), ((53298722692266759816982454094442862598817025730836180478076534082836155192763445232653394135429220747908859005700982537291462320762218422648408546012375717 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS001G007082F03AtanShifted : QI := ⟨((53298722688833674771840730901701246086498282998175689926877792448075276477539556315804091096089645001560201870599170831933618371313767585684658230787233115 : Rat) / (9009 * 2 ^ 507)), ((53298722692266759816982454094442862598817025730836180478076534082836155192763445232653394135429220747908859005700982537291462320762218422648408546012375717 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS001G007082F03AtanPositive : QI := ⟨((560380245189058347154245139564428247678291108573507024606818746714148887279369371207728360030721849559085884900069180453465196307843131828457847316790871618626798577444971 : Rat) / (859165191650390625 * 2 ^ 507)), ((560380245189385751659404070135424043449009300803640194604900275156355664847789311293650912848762486776408465285528204583188949317384049376826859653934497523268060583368597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G007082F03AtanValue : QI := ⟨((1711583803643 : Rat) / 1099511627776), ((1711583803645 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f0253cd4fd4176a7 : q11EdgeS001G007082F03AtanSeries.lo = N3.frac (53298722688833674771840730901701246086498282998175689926877792448075276477539556315804091096089645001560201870599170831933618371313767585684658230787233115) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G007082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1d5659d44773fa51 : q11EdgeS001G007082F03AtanSeries.hi = N3.frac (53298722692266759816982454094442862598817025730836180478076534082836155192763445232653394135429220747908859005700982537291462320762218422648408546012375717) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G007082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F03AtanSeries_exact : atser q11EdgeS001G007082F03AtanRatio = q11EdgeS001G007082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G007082F03AtanRatio q11EdgeS001G007082F03AtanDown q11EdgeS001G007082F03AtanUp q11EdgeS001G007082F03AtanH0 q11EdgeS001G007082F03AtanP6 q11EdgeS001G007082F03AtanSeries
    q11EdgeS001G007082F03AtanDown_exact q11EdgeS001G007082F03AtanUp_exact q11EdgeS001G007082F03AtanH0_exact q11EdgeS001G007082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082F03AtanDown = N3.frac (7763027185) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G007082F03AtanUp = N3.frac (15526054371) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G007082F03AtanH0 = N3.frac (1747441639072534576796501919238637071358293470750282459948813705369273097173795548198363346017596357644758167028896884257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e56a3fad6c182035
  have hBridge7 : q11EdgeS001G007082F03AtanP6 = N3.frac (47904166047016516538210996571950820518384302375373453205875297124562368973375642533613709279500030069314413496337890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_46c1a23a8794903e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (7763027185 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7763027185 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G007082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (7763027185 : Int) * (1747441639072534576796501919238637071358293470750282459948813705369273097173795548198363346017596357644758167028896884257 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (13565436948321044106523714611954214087303217088642445083011314503282247517049321510295872427642162012753240223396097193048889526545 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G007082F03AtanDown * q11EdgeS001G007082F03AtanH0) = N3.frac (13565436948321044106523714611954214087303217088642445083011314503282247517049321510295872427642162012753240223396097193048889526545) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7763027185 : Int) * (47904166047016516538210996571950820518384302375373453205875297124562368973375642533613709279500030069314413496337890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (371881343297743206030134057653996028167273131617284191764535333297930001568315654205285501425445496636405226284401942867431640625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G007082F03AtanDown * q11EdgeS001G007082F03AtanP6) = N3.frac (371881343297743206030134057653996028167273131617284191764535333297930001568315654205285501425445496636405226284401942867431640625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (371881343297743206030134057653996028167273131617284191764535333297930001568315654205285501425445496636405226284401942867431640625 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (371881343297743206030134057653996028167273131617284191764535333297930001568315654205285501425445496636405226284401942867431640625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G007082F03AtanDown * q11EdgeS001G007082F03AtanP6) / (13 : Rat)) = N3.frac (371881343297743206030134057653996028167273131617284191764535333297930001568315654205285501425445496636405226284401942867431640625) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((13565436948321044106523714611954214087303217088642445083011314503282247517049321510295872427642162012753240223396097193048889526545 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (371881343297743206030134057653996028167273131617284191764535333297930001568315654205285501425445496636405226284401942867431640625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (53298722688833674771840730901701246086498282998175689926877792448075276477539556315804091096089645001560201870599170831933618371313767585684658230787233115 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G007082F03AtanDown * q11EdgeS001G007082F03AtanH0) - ((q11EdgeS001G007082F03AtanDown * q11EdgeS001G007082F03AtanP6) / (13 : Rat))) = N3.frac (53298722688833674771840730901701246086498282998175689926877792448075276477539556315804091096089645001560201870599170831933618371313767585684658230787233115) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((13565436948321044106523714611954214087303217088642445083011314503282247517049321510295872427642162012753240223396097193048889526545 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (371881343297743206030134057653996028167273131617284191764535333297930001568315654205285501425445496636405226284401942867431640625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (53298722688833674771841246329243056758581840763979598365372832288635698033429341961776042027071818687056930396304146499391956428957397766777472491041139365 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G007082F03AtanDown * q11EdgeS001G007082F03AtanH0) + ((q11EdgeS001G007082F03AtanDown * q11EdgeS001G007082F03AtanP6) / (13 : Rat))) = N3.frac (53298722688833674771841246329243056758581840763979598365372832288635698033429341961776042027071818687056930396304146499391956428957397766777472491041139365) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((15526054371 : Int) * 549755813888 - (7763027185 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G007082F03AtanUp - q11EdgeS001G007082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((53298722688833674771841246329243056758581840763979598365372832288635698033429341961776042027071818687056930396304146499391956428957397766777472491041139365 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (53298722692266759816982454094442862598817025730836180478076534082836155192763445232653394135429220747908859005700982537291462320762218422648408546012375717 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G007082F03AtanDown * q11EdgeS001G007082F03AtanH0) + ((q11EdgeS001G007082F03AtanDown * q11EdgeS001G007082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G007082F03AtanUp - q11EdgeS001G007082F03AtanDown)) = N3.frac (53298722692266759816982454094442862598817025730836180478076534082836155192763445232653394135429220747908859005700982537291462320762218422648408546012375717) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G007082F03AtanSeries.lo = N3.frac (53298722688833674771840730901701246086498282998175689926877792448075276477539556315804091096089645001560201870599170831933618371313767585684658230787233115) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f0253cd4fd4176a7
  have hBridge52 : q11EdgeS001G007082F03AtanSeries.hi = N3.frac (53298722692266759816982454094442862598817025730836180478076534082836155192763445232653394135429220747908859005700982537291462320762218422648408546012375717) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1d5659d44773fa51
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (53298722688833674771840730901701246086498282998175689926877792448075276477539556315804091096089645001560201870599170831933618371313767585684658230787233115 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (53298722688833674771840730901701246086498282998175689926877792448075276477539556315804091096089645001560201870599170831933618371313767585684658230787233115 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G007082F03AtanDown * q11EdgeS001G007082F03AtanH0) - ((q11EdgeS001G007082F03AtanDown * q11EdgeS001G007082F03AtanP6) / (13 : Rat))) = q11EdgeS001G007082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (53298722692266759816982454094442862598817025730836180478076534082836155192763445232653394135429220747908859005700982537291462320762218422648408546012375717 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (53298722692266759816982454094442862598817025730836180478076534082836155192763445232653394135429220747908859005700982537291462320762218422648408546012375717 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G007082F03AtanDown * q11EdgeS001G007082F03AtanH0) + ((q11EdgeS001G007082F03AtanDown * q11EdgeS001G007082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G007082F03AtanUp - q11EdgeS001G007082F03AtanDown)) = q11EdgeS001G007082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f2516a259a315104 : q11EdgeS001G007082F03AtanShifted.lo = N3.frac (53298722688833674771840730901701246086498282998175689926877792448075276477539556315804091096089645001560201870599170831933618371313767585684658230787233115) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G007082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_986ff5b55e3ab7b9 : q11EdgeS001G007082F03AtanShifted.hi = N3.frac (53298722692266759816982454094442862598817025730836180478076534082836155192763445232653394135429220747908859005700982537291462320762218422648408546012375717) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G007082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F03AtanShifted_exact : atanS q11EdgeS001G007082F03AtanReduced = q11EdgeS001G007082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G007082F03AtanReduced q11EdgeS001G007082F03AtanRatio q11EdgeS001G007082F03AtanIndex q11EdgeS001G007082F03AtanSeries q11EdgeS001G007082F03AtanShifted
    q11EdgeS001G007082F03AtanIndex_exact q11EdgeS001G007082F03AtanRatio_exact q11EdgeS001G007082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082F03AtanSeries.lo = N3.frac (53298722688833674771840730901701246086498282998175689926877792448075276477539556315804091096089645001560201870599170831933618371313767585684658230787233115) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f0253cd4fd4176a7
  have hBridge5 : q11EdgeS001G007082F03AtanSeries.hi = N3.frac (53298722692266759816982454094442862598817025730836180478076534082836155192763445232653394135429220747908859005700982537291462320762218422648408546012375717) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1d5659d44773fa51
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (53298722688833674771840730901701246086498282998175689926877792448075276477539556315804091096089645001560201870599170831933618371313767585684658230787233115 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (53298722688833674771840730901701246086498282998175689926877792448075276477539556315804091096089645001560201870599170831933618371313767585684658230787233115 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G007082F03AtanSeries.lo) = N3.frac (53298722688833674771840730901701246086498282998175689926877792448075276477539556315804091096089645001560201870599170831933618371313767585684658230787233115) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (53298722692266759816982454094442862598817025730836180478076534082836155192763445232653394135429220747908859005700982537291462320762218422648408546012375717 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (53298722692266759816982454094442862598817025730836180478076534082836155192763445232653394135429220747908859005700982537291462320762218422648408546012375717 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G007082F03AtanSeries.hi) = N3.frac (53298722692266759816982454094442862598817025730836180478076534082836155192763445232653394135429220747908859005700982537291462320762218422648408546012375717) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G007082F03AtanShifted.lo = N3.frac (53298722688833674771840730901701246086498282998175689926877792448075276477539556315804091096089645001560201870599170831933618371313767585684658230787233115) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f2516a259a315104
  have hBridge17 : q11EdgeS001G007082F03AtanShifted.hi = N3.frac (53298722692266759816982454094442862598817025730836180478076534082836155192763445232653394135429220747908859005700982537291462320762218422648408546012375717) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_986ff5b55e3ab7b9
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (53298722688833674771840730901701246086498282998175689926877792448075276477539556315804091096089645001560201870599170831933618371313767585684658230787233115 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (53298722688833674771840730901701246086498282998175689926877792448075276477539556315804091096089645001560201870599170831933618371313767585684658230787233115 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G007082F03AtanSeries.lo) = q11EdgeS001G007082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (53298722692266759816982454094442862598817025730836180478076534082836155192763445232653394135429220747908859005700982537291462320762218422648408546012375717 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (53298722692266759816982454094442862598817025730836180478076534082836155192763445232653394135429220747908859005700982537291462320762218422648408546012375717 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G007082F03AtanSeries.hi) = q11EdgeS001G007082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G007082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_313016f564c7d5cb : q11EdgeS001G007082F03AtanPositive.lo = N3.frac (560380245189058347154245139564428247678291108573507024606818746714148887279369371207728360030721849559085884900069180453465196307843131828457847316790871618626798577444971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G007082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d6b2f777e11c23ed : q11EdgeS001G007082F03AtanPositive.hi = N3.frac (560380245189385751659404070135424043449009300803640194604900275156355664847789311293650912848762486776408465285528204583188949317384049376826859653934497523268060583368597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G007082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F03AtanPositive_exact : atanP q11EdgeS001G007082F03AtanMagnitude = q11EdgeS001G007082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G007082F03AtanMagnitude q11EdgeS001G007082F03AtanReduced q11EdgeS001G007082F03AtanShifted q11EdgeS001G007082F03AtanPositive
    q11EdgeS001G007082F03AtanReduced_exact q11EdgeS001G007082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082F03AtanMagnitude = N3.frac (29554250530115688541509) (417331557950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (417331557950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417331557949999999999 rfl
  have hInt7 : (1 : Int) * 417331557950000000000 < (29554250530115688541509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29136918972165688541508 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G007082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G007082F03AtanShifted.lo = N3.frac (53298722688833674771840730901701246086498282998175689926877792448075276477539556315804091096089645001560201870599170831933618371313767585684658230787233115) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f2516a259a315104
  have hBridge24 : q11EdgeS001G007082F03AtanShifted.hi = N3.frac (53298722692266759816982454094442862598817025730836180478076534082836155192763445232653394135429220747908859005700982537291462320762218422648408546012375717) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_986ff5b55e3ab7b9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (53298722692266759816982454094442862598817025730836180478076534082836155192763445232653394135429220747908859005700982537291462320762218422648408546012375717 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (560380245189058347154245139564428247678291108573507024606818746714148887279369371207728360030721849559085884900069180453465196307843131828457847316790871618626798577444971 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G007082F03AtanShifted.hi) = N3.frac (560380245189058347154245139564428247678291108573507024606818746714148887279369371207728360030721849559085884900069180453465196307843131828457847316790871618626798577444971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (53298722688833674771840730901701246086498282998175689926877792448075276477539556315804091096089645001560201870599170831933618371313767585684658230787233115 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (560380245189385751659404070135424043449009300803640194604900275156355664847789311293650912848762486776408465285528204583188949317384049376826859653934497523268060583368597 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G007082F03AtanShifted.lo) = N3.frac (560380245189385751659404070135424043449009300803640194604900275156355664847789311293650912848762486776408465285528204583188949317384049376826859653934497523268060583368597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G007082F03AtanPositive.lo = N3.frac (560380245189058347154245139564428247678291108573507024606818746714148887279369371207728360030721849559085884900069180453465196307843131828457847316790871618626798577444971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_313016f564c7d5cb
  have hBridge46 : q11EdgeS001G007082F03AtanPositive.hi = N3.frac (560380245189385751659404070135424043449009300803640194604900275156355664847789311293650912848762486776408465285528204583188949317384049376826859653934497523268060583368597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d6b2f777e11c23ed
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (560380245189058347154245139564428247678291108573507024606818746714148887279369371207728360030721849559085884900069180453465196307843131828457847316790871618626798577444971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (560380245189058347154245139564428247678291108573507024606818746714148887279369371207728360030721849559085884900069180453465196307843131828457847316790871618626798577444971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G007082F03AtanShifted.hi) = q11EdgeS001G007082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (560380245189385751659404070135424043449009300803640194604900275156355664847789311293650912848762486776408465285528204583188949317384049376826859653934497523268060583368597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (560380245189385751659404070135424043449009300803640194604900275156355664847789311293650912848762486776408465285528204583188949317384049376826859653934497523268060583368597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G007082F03AtanShifted.lo) = q11EdgeS001G007082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G007082F03AtanValue_exact : atanI q11EdgeS001G007082F03AtanArgument = q11EdgeS001G007082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G007082F03AtanArgument q11EdgeS001G007082F03AtanMagnitude q11EdgeS001G007082F03AtanPositive q11EdgeS001G007082F03AtanValue
    q11EdgeS001G007082F03AtanMagnitude_exact q11EdgeS001G007082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082F03AtanArgument = N3.frac (29554250530115688541509) (417331557950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (417331557950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417331557949999999999 rfl
  have hInt7 : (0 : Int) * 417331557950000000000 ≤ (29554250530115688541509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29554250530115688541509 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G007082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G007082F03AtanPositive.lo = N3.frac (560380245189058347154245139564428247678291108573507024606818746714148887279369371207728360030721849559085884900069180453465196307843131828457847316790871618626798577444971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_313016f564c7d5cb
  have hBridge10 : q11EdgeS001G007082F03AtanPositive.hi = N3.frac (560380245189385751659404070135424043449009300803640194604900275156355664847789311293650912848762486776408465285528204583188949317384049376826859653934497523268060583368597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d6b2f777e11c23ed
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1711583803643 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (560380245189058347154245139564428247678291108573507024606818746714148887279369371207728360030721849559085884900069180453465196307843131828457847316790871618626798577444971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 97697027219645973059410290076661622115212017236566738240112832145712109959986050650711203402445036411463783797852104074042397328408866036270460854037585742201263275114496 rfl
  have hInt13 : (560380245189058347154245139564428247678291108573507024606818746714148887279369371207728360030721849559085884900069180453465196307843131828457847316790871618626798577444971 : Int) * 1099511627776 < ((1711583803643 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 262288031209752734300804870796383309065448727304472943015441024484879557176362985786585918933542152941225890729799124926470765076643398441481452049437614257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G007082F03AtanPositive.lo) = N3.frac (1711583803643) 1099511627776 := root129_rdn_cert (1711583803643 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1711583803645 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (560380245189385751659404070135424043449009300803640194604900275156355664847789311293650912848762486776408465285528204583188949317384049376826859653934497523268060583368597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 97697029198738807398151670318432706464348614537075191633374521348091979032736365846611046801095271155435251091226331805642347007172570288732772665476927210190240871350271 rfl
  have hInt17 : (560380245189385751659404070135424043449009300803640194604900275156355664847789311293650912848762486776408465285528204583188949317384049376826859653934497523268060583368597 : Int) * 1099511627776 ≤ (1711583803645 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 262288029230659899962063490554612224716312130003964489622179335282499688103612670590686075534891918197254423436424897194870815397879694189019140237998272789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G007082F03AtanPositive.hi) = N3.frac (1711583803645) 1099511627776 := root129_rup_cert (1711583803645 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G007082F03AtanValue.lo = N3.frac (1711583803643) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G007082F03AtanValue.hi = N3.frac (1711583803645) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1711583803643 : Int) * 1099511627776 = (1711583803643 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G007082F03AtanPositive.lo) = q11EdgeS001G007082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1711583803645 : Int) * 1099511627776 = (1711583803645 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G007082F03AtanPositive.hi) = q11EdgeS001G007082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G007082F03 : EV := ⟨⟨((1294099092143 : Rat) / 274877906944), ((5176396368579 : Rat) / 1099511627776)⟩, ⟨((3904501612837 : Rat) / 2199023255552), ((3904501612839 : Rat) / 2199023255552)⟩, ⟨((1711583803643 : Rat) / 1099511627776), ((1711583803645 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G007082F03AtU_exact : edge q11EdgeS001G007082F03U q11EdgeS001G007082Y = q11EdgeS001G007082F03 := by
  refine q11Edge082_exact q11EdgeS001G007082F03U q11EdgeS001G007082Y q11EdgeS001G007082F03LogArgument q11EdgeS001G007082F03AtanArgument q11EdgeS001G007082F03LogValue q11EdgeS001G007082F03AtanValue q11EdgeS001G007082F03
    q11EdgeS001G007082F03LogArgument_exact q11EdgeS001G007082F03AtanArgument_exact q11EdgeS001G007082F03LogValue_exact q11EdgeS001G007082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082F03U = N3.frac (29554250530115688541509) (5006642345846226205000) := rfl
  have hBridge5 : q11EdgeS001G007082Y = N3.frac (83466311590000000) (1001328469169245241) := rfl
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
  have hInt17 : 0 < (5006642345846226205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5006642345846226204999 rfl
  have hInt18 : (0 : Int) * 5006642345846226205000 ≤ (29554250530115688541509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29554250530115688541509 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G007082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001328469169245241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001328469169245240 rfl
  have hInt22 : (0 : Int) * 1001328469169245241 ≤ (83466311590000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83466311590000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G007082F03LogValue.lo = N3.frac (3904501612837) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G007082F03LogValue.hi = N3.frac (3904501612839) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3904501612837 : Int) * (2199023255552 : Int) = (3904501612837 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F03LogValue.lo) = N3.frac (3904501612837) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3904501612839 : Int) * (2199023255552 : Int) = (3904501612839 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F03LogValue.hi) = N3.frac (3904501612839) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G007082F03AtanValue.lo = N3.frac (1711583803643) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G007082F03AtanValue.hi = N3.frac (1711583803645) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3904501612837 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1705478357285 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F03LogValue.lo) - (1 : Rat)) = N3.frac (1705478357285) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2201944590149454130738502828032000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29554250530115688541509 : Int) * (1705478357285 : Int) * (2201944590149454130738502828032000 : Int) = (10080826928978208982955893371008613 : Int) * 5006642345846226205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F03LogValue.lo) - (1 : Rat))) = N3.frac (10080826928978208982955893371008613) (2201944590149454130738502828032000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8601346055271305198197276672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (83466311590000000 : Int) * (1711583803643 : Int) * (8601346055271305198197276672 : Int) = (1116090523963000118143515625 : Int) * 1001328469169245241 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G007082Y * q11EdgeS001G007082F03AtanValue.lo) = N3.frac (1116090523963000118143515625) (8601346055271305198197276672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2201944590149454130738502828032000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8601346055271305198197276672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2201944590149454130738502828032000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((10080826928978208982955893371008613 : Int) * 8601346055271305198197276672 + (1116090523963000118143515625 : Int) * 2201944590149454130738502828032000) * (2201944590149454130738502828032000 : Int) = (10366546103112737013200633371008613 : Int) * 2201944590149454130738502828032000 * 8601346055271305198197276672 := rfl
  have hBridge57 : ((q11EdgeS001G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082F03AtanValue.lo)) = N3.frac (10366546103112737013200633371008613) (2201944590149454130738502828032000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3904501612839 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1705478357287 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F03LogValue.hi) - (1 : Rat)) = N3.frac (1705478357287) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11009722950747270653692514140160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29554250530115688541509 : Int) * (1705478357287 : Int) * (11009722950747270653692514140160000 : Int) = (50404134644950153415839698232126083 : Int) * 5006642345846226205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F03LogValue.hi) - (1 : Rat))) = N3.frac (50404134644950153415839698232126083) (11009722950747270653692514140160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8601346055271305198197276672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (83466311590000000 : Int) * (1711583803645 : Int) * (8601346055271305198197276672 : Int) = (1116090523964304279262109375 : Int) * 1001328469169245241 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G007082Y * q11EdgeS001G007082F03AtanValue.hi) = N3.frac (1116090523964304279262109375) (8601346055271305198197276672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11009722950747270653692514140160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8601346055271305198197276672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11009722950747270653692514140160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((50404134644950153415839698232126083 : Int) * 8601346055271305198197276672 + (1116090523964304279262109375 : Int) * 11009722950747270653692514140160000) * (11009722950747270653692514140160000 : Int) = (51832730515624462893295198232126083 : Int) * 11009722950747270653692514140160000 * 8601346055271305198197276672 := rfl
  have hBridge77 : ((q11EdgeS001G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082F03AtanValue.hi)) = N3.frac (51832730515624462893295198232126083) (11009722950747270653692514140160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2201944590149454130738502828032000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5176396368572 : Int) * 2201944590149454130738502828032000 ≤ (10366546103112737013200633371008613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2039768719961837866869201135730688 rfl
  have hInt80 : (10366546103112737013200633371008613 : Int) * 1099511627776 < ((5176396368572 : Int)+1) * 2201944590149454130738502828032000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162175870187616263869301692301311 rfl
  have hBridge81 : (rdn ((q11EdgeS001G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082F03AtanValue.lo))) = N3.frac (5176396368572) 1099511627776 := root129_rdn_cert (5176396368572 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11009722950747270653692514140160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5176396368579 : Int)-1) * 11009722950747270653692514140160000 < (51832730515624462893295198232126083 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10966433713875582942406904704401407 rfl
  have hInt84 : (51832730515624462893295198232126083 : Int) * 1099511627776 ≤ (5176396368579 : Int) * 11009722950747270653692514140160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43289236871687711285609435758592 rfl
  have hBridge85 : (rup ((q11EdgeS001G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082F03AtanValue.hi))) = N3.frac (5176396368579) 1099511627776 := root129_rup_cert (5176396368579 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G007082F03.g.lo = N3.frac (1294099092143) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5176396368572 : Int) * 274877906944 = (1294099092143 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082F03AtanValue.lo))) = q11EdgeS001G007082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G007082F03.g.hi = N3.frac (5176396368579) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5176396368579 : Int) * 1099511627776 = (5176396368579 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G007082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082F03AtanValue.hi))) = q11EdgeS001G007082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G007082F03.l.lo = N3.frac (3904501612837) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3904501612837 : Int) * 2199023255552 = (3904501612837 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F03LogValue.lo) = q11EdgeS001G007082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G007082F03.l.hi = N3.frac (3904501612839) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3904501612839 : Int) * 2199023255552 = (3904501612839 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F03LogValue.hi) = q11EdgeS001G007082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G007082F03.a.lo = N3.frac (1711583803643) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1711583803643 : Int) * 1099511627776 = (1711583803643 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G007082F03AtanValue.lo = q11EdgeS001G007082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G007082F03.a.hi = N3.frac (1711583803645) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1711583803645 : Int) * 1099511627776 = (1711583803645 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G007082F03AtanValue.hi = q11EdgeS001G007082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G007082F03_exact : edge (q11EdgeS001G007082X + frequencyEdge 3) q11EdgeS001G007082Y = q11EdgeS001G007082F03 := by
  rw [q11EdgeS001G007082F03U_exact]
  exact q11EdgeS001G007082F03AtU_exact

end Li2Lean.P0.Q11Data
end
