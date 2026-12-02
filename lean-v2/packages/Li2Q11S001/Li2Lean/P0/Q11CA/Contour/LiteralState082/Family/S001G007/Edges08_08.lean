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
def q11EdgeS001G007082P08U : Rat := ((5772699387346114067759 : Rat) / 5006642345846226205000)
def q11EdgeS001G007082P08LogArgument : Rat := ((33498223845927174910891206475366681643282081 : Rat) / 25066467579220602928519400240028702025000000)
def q11EdgeS001G007082P08AtanArgument : Rat := ((5772699387346114067759 : Rat) / 417331557950000000000)
theorem q11EdgeS001G007082P08U_exact : q11EdgeS001G007082X - pinnedEdge 8 = q11EdgeS001G007082P08U := by
  have hBridge1 : q11EdgeS001G007082X = N3.frac (12031002319653896824009) (5006642345846226205000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031002319653896824009 : Int) * 32 - (40 : Int) * 5006642345846226205000) * (5006642345846226205000 : Int) = (5772699387346114067759 : Int) * 5006642345846226205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G007082X - pinnedEdge 8) = N3.frac (5772699387346114067759) (5006642345846226205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G007082P08U = N3.frac (5772699387346114067759) (5006642345846226205000) := rfl
  have hInt9 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5772699387346114067759 : Int) * 5006642345846226205000 = (5772699387346114067759 : Int) * 5006642345846226205000 := rfl
  have hBridge12 : (q11EdgeS001G007082X - pinnedEdge 8) = q11EdgeS001G007082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G007082P08LogArgument_exact : q11EdgeS001G007082P08U ^ 2 + q11EdgeS001G007082Y ^ 2 = q11EdgeS001G007082P08LogArgument := by
  have hBridge1 : q11EdgeS001G007082P08U = N3.frac (5772699387346114067759) (5006642345846226205000) := rfl
  have hInt2 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5772699387346114067759 : Int) * (5772699387346114067759 : Int) * (25066467579220602928519400240028702025000000 : Int) = (33324058216666200702688706475366681643282081 : Int) * 5006642345846226205000 * 5006642345846226205000 := rfl
  have hBridge6 : (q11EdgeS001G007082P08U * q11EdgeS001G007082P08U) = N3.frac (33324058216666200702688706475366681643282081) (25066467579220602928519400240028702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P08U ^ 2) = (q11EdgeS001G007082P08U * q11EdgeS001G007082P08U) := pow_two q11EdgeS001G007082P08U
  have hBridge8 : (q11EdgeS001G007082P08U ^ 2) = N3.frac (33324058216666200702688706475366681643282081) (25066467579220602928519400240028702025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((33324058216666200702688706475366681643282081 : Int) * 1002658703168824117140776009601148081 + (6966625170438968328100000000000000 : Int) * 25066467579220602928519400240028702025000000) * (25066467579220602928519400240028702025000000 : Int) = (33498223845927174910891206475366681643282081 : Int) * 25066467579220602928519400240028702025000000 * 1002658703168824117140776009601148081 := rfl
  have hBridge21 : ((q11EdgeS001G007082P08U ^ 2) + (q11EdgeS001G007082Y ^ 2)) = N3.frac (33498223845927174910891206475366681643282081) (25066467579220602928519400240028702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G007082P08LogArgument = N3.frac (33498223845927174910891206475366681643282081) (25066467579220602928519400240028702025000000) := rfl
  have hInt23 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33498223845927174910891206475366681643282081 : Int) * 25066467579220602928519400240028702025000000 = (33498223845927174910891206475366681643282081 : Int) * 25066467579220602928519400240028702025000000 := rfl
  have hBridge26 : ((q11EdgeS001G007082P08U ^ 2) + (q11EdgeS001G007082Y ^ 2)) = q11EdgeS001G007082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G007082P08AtanArgument_exact : q11EdgeS001G007082P08U / q11EdgeS001G007082Y = q11EdgeS001G007082P08AtanArgument := by
  have hBridge1 : q11EdgeS001G007082P08U = N3.frac (5772699387346114067759) (5006642345846226205000) := rfl
  have hBridge2 : q11EdgeS001G007082Y = N3.frac (83466311590000000) (1001328469169245241) := rfl
  have hInt3 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (83466311590000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5772699387346114067759 : Int) * 1001328469169245241 * (417331557950000000000 : Int) = (5772699387346114067759 : Int) * 5006642345846226205000 * (83466311590000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G007082P08U / q11EdgeS001G007082Y) = N3.frac (5772699387346114067759) (417331557950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G007082P08AtanArgument = N3.frac (5772699387346114067759) (417331557950000000000) := rfl
  have hInt10 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5772699387346114067759 : Int) * 417331557950000000000 = (5772699387346114067759 : Int) * 417331557950000000000 := rfl
  have hBridge13 : (q11EdgeS001G007082P08U / q11EdgeS001G007082Y) = q11EdgeS001G007082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G007082P08LogK : Int := 1
def q11EdgeS001G007082P08LogDown : Rat := ((734680435367 : Rat) / 1099511627776)
def q11EdgeS001G007082P08LogUp : Rat := ((91835054421 : Rat) / 137438953472)
def q11EdgeS001G007082P08LogY : Rat := ((-364831192409 : Rat) / 1834192063143)
theorem q11EdgeS001G007082P08LogK_exact : logRed q11EdgeS001G007082P08LogArgument = q11EdgeS001G007082P08LogK := by
  have hBridge1 : q11EdgeS001G007082P08LogArgument = N3.frac (33498223845927174910891206475366681643282081) (25066467579220602928519400240028702025000000) := rfl
  have hInt2 : (25066467579220602928519400240028702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4609285525351558661735591898588749744907679 : Int) * 33498223845927174910891206475366681643282081 + (6159738216405657194465417967901129236911916 : Int) * 25066467579220602928519400240028702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G007082P08LogArgument.num = (33498223845927174910891206475366681643282081 : Int) ∧ q11EdgeS001G007082P08LogArgument.den = (25066467579220602928519400240028702025000000 : Nat) := N3.canonical hInt2 (-4609285525351558661735591898588749744907679) (6159738216405657194465417967901129236911916) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33498223845927174910891206475366681643282081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33498223845927174910891206475366681643282081 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33498223845927174910891206475366681643282081 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25066467579220602928519400240028702025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25066467579220602928519400240028702025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25066467579220602928519400240028702025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33498223845927174910891206475366681643282081 : Int) * 1 * (25066467579220602928519400240028702025000000 : Int) = (33498223845927174910891206475366681643282081 : Int) * 25066467579220602928519400240028702025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G007082P08LogArgument / pow2z (0 : Int)) = N3.frac (33498223845927174910891206475366681643282081) (25066467579220602928519400240028702025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25066467579220602928519400240028702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25066467579220602928519400240028702024999999 rfl
  have hInt41 : (4 : Int) * 25066467579220602928519400240028702025000000 < (33498223845927174910891206475366681643282081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 228801220899113018596018465985236829846242 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G007082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G007082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G007082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33498223845927174910891206475366681643282081 : Int) - (Nat.log2 25066467579220602928519400240028702025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G007082P08LogArgument (0) he hBridge42
theorem q11EdgeS001G007082P08LogDown_exact : rdn (q11EdgeS001G007082P08LogArgument / pow2z q11EdgeS001G007082P08LogK) = q11EdgeS001G007082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G007082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G007082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G007082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P08LogArgument = N3.frac (33498223845927174910891206475366681643282081) (25066467579220602928519400240028702025000000) := rfl
  have hInt10 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50132935158441205857038800480057404050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33498223845927174910891206475366681643282081 : Int) * 1 * (50132935158441205857038800480057404050000000 : Int) = (33498223845927174910891206475366681643282081 : Int) * 25066467579220602928519400240028702025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P08LogArgument / pow2z q11EdgeS001G007082P08LogK) = N3.frac (33498223845927174910891206475366681643282081) (50132935158441205857038800480057404050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50132935158441205857038800480057404050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734680435367 : Int) * 50132935158441205857038800480057404050000000 ≤ (33498223845927174910891206475366681643282081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11040870105321884474909571474830419092681856 rfl
  have hInt18 : (33498223845927174910891206475366681643282081 : Int) * 1099511627776 < ((734680435367 : Int)+1) * 50132935158441205857038800480057404050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39092065053119321382129229005226984957318143 rfl
  have hBridge19 : (rdn (q11EdgeS001G007082P08LogArgument / pow2z q11EdgeS001G007082P08LogK)) = N3.frac (734680435367) 1099511627776 := root129_rdn_cert (734680435367 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G007082P08LogDown = N3.frac (734680435367) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734680435367 : Int) * 1099511627776 = (734680435367 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G007082P08LogArgument / pow2z q11EdgeS001G007082P08LogK)) = q11EdgeS001G007082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G007082P08LogUp_exact : rup (q11EdgeS001G007082P08LogArgument / pow2z q11EdgeS001G007082P08LogK) = q11EdgeS001G007082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G007082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G007082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G007082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P08LogArgument = N3.frac (33498223845927174910891206475366681643282081) (25066467579220602928519400240028702025000000) := rfl
  have hInt10 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50132935158441205857038800480057404050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33498223845927174910891206475366681643282081 : Int) * 1 * (50132935158441205857038800480057404050000000 : Int) = (33498223845927174910891206475366681643282081 : Int) * 25066467579220602928519400240028702025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P08LogArgument / pow2z q11EdgeS001G007082P08LogK) = N3.frac (33498223845927174910891206475366681643282081) (50132935158441205857038800480057404050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50132935158441205857038800480057404050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734680435368 : Int)-1) * 50132935158441205857038800480057404050000000 < (33498223845927174910891206475366681643282081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11040870105321884474909571474830419092681855 rfl
  have hInt18 : (33498223845927174910891206475366681643282081 : Int) * 1099511627776 ≤ (734680435368 : Int) * 50132935158441205857038800480057404050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39092065053119321382129229005226984957318144 rfl
  have hBridge19 : (rup (q11EdgeS001G007082P08LogArgument / pow2z q11EdgeS001G007082P08LogK)) = N3.frac (734680435368) 1099511627776 := root129_rup_cert (734680435368 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G007082P08LogUp = N3.frac (91835054421) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734680435368 : Int) * 137438953472 = (91835054421 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G007082P08LogArgument / pow2z q11EdgeS001G007082P08LogK)) = q11EdgeS001G007082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G007082P08LogY_exact : logCoordinate q11EdgeS001G007082P08LogDown = q11EdgeS001G007082P08LogY := by
  have hBridge1 : q11EdgeS001G007082P08LogDown = N3.frac (734680435367) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((734680435367 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-364831192409 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G007082P08LogDown - (1 : Rat)) = N3.frac (-364831192409) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((734680435367 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1834192063143 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G007082P08LogDown + (1 : Rat)) = N3.frac (1834192063143) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1834192063143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1834192063143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-364831192409 : Int) * 1099511627776 * (1834192063143 : Int) = (-364831192409 : Int) * 1099511627776 * (1834192063143 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G007082P08LogDown - (1 : Rat)) / (q11EdgeS001G007082P08LogDown + (1 : Rat))) = N3.frac (-364831192409) (1834192063143) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G007082P08LogDown = ((q11EdgeS001G007082P08LogDown - (1 : Rat)) / (q11EdgeS001G007082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G007082P08LogDown = N3.frac (-364831192409) (1834192063143) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G007082P08LogY = N3.frac (-364831192409) (1834192063143) := rfl
  have hInt23 : (1834192063143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1834192063143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-364831192409 : Int) * 1834192063143 = (-364831192409 : Int) * 1834192063143 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G007082P08LogDown = q11EdgeS001G007082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G007082P08LogH0 : Rat := ((168165486175724886060148456242650023441117335111637467430229468032883750793536840857275944264582216157685526143553724619002188 : Rat) / 165923854476909719128690499838753204267030080053480962370464035063379746220498417568652443285982477482021315987188955161890865)
def q11EdgeS001G007082P08LogH1 : Rat := ((16841483108580889299917308169017673985244104791579146740010394942034576580826298189626267151568059083 : Rat) / 49319561689333961595969154457270131219184050557681031576677840948255743063493771291386436456764312385)
def q11EdgeS001G007082P08LogH2 : Rat := ((3017458932116388657437985648130968318921700927719692706583070509371443466848 : Rat) / 14659852092373603303280225498052825041941910058399221455036119880594642646865)
def q11EdgeS001G007082P08LogH3 : Rat := ((128455835027210946519415677353291457186501269271895 : Rat) / 871505163504923250421969955572869416183228085071277)
def q11EdgeS001G007082P08LogH4 : Rat := ((4244975773339519878048052 : Rat) / 37006865769464523889422939)
def q11EdgeS001G007082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G007082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G007082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G007082P08LogP1 : Rat := ((133101798954572779223281 : Rat) / 3364260524496774899038449)
def q11EdgeS001G007082P08LogP2 : Rat := ((17716088884943511384160679952534770385652404961 : Rat) / 11318248876687314940545064358089213197184780325601)
def q11EdgeS001G007082P08LogP3 : Rat := ((2358043301025092697532460184900401606034973144974253876134011251097041 : Rat) / 38077537902269099489039546748189155953095870281556419363730181508038032849)
def q11EdgeS001G007082P08LogP4 : Rat := ((313859805379219028546603165286006588690318018311401911807444431249006905673765392203137411521 : Rat) / 128102757634633666483036764824078262906971559890080601497864521943521410554529276081523211576011201)
def q11EdgeS001G007082P08LogP5 : Rat := ((41775304715506151242685396226347379604701533955696196624858991370863478755311538125319379449628836728976311240820401 : Rat) / 430971050589375893840754545035722608485792415723327174988218272891895444728567318360136216327227214239016405161529753667249)
def q11EdgeS001G007082P08LogP6 : Rat := ((5560368209509315935641503581576682252092872546304150111699407743012284189484078771968523088005134449222311283369569908182426172625998955681 : Rat) / 1449898892698739853590696764297148216479254060801211089578895002476536829492690726083561287799840982558642920158528689407908006204074159081603056801)
theorem q11EdgeS001G007082P08LogH6_exact : hsum (q11EdgeS001G007082P08LogY ^ 2) 6 0 = q11EdgeS001G007082P08LogH6 := by
  have hBridge1 : q11EdgeS001G007082P08LogY = N3.frac (-364831192409) (1834192063143) := rfl
  have hInt2 : (1834192063143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834192063143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364260524496774899038449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364831192409 : Int) * (-364831192409 : Int) * (3364260524496774899038449 : Int) = (133101798954572779223281 : Int) * 1834192063143 * 1834192063143 := rfl
  have hBridge6 : (q11EdgeS001G007082P08LogY * q11EdgeS001G007082P08LogY) = N3.frac (133101798954572779223281) (3364260524496774899038449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P08LogY ^ 2) = (q11EdgeS001G007082P08LogY * q11EdgeS001G007082P08LogY) := pow_two q11EdgeS001G007082P08LogY
  have hBridge8 : (q11EdgeS001G007082P08LogY ^ 2) = N3.frac (133101798954572779223281) (3364260524496774899038449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G007082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G007082P08LogH5_exact : hsum (q11EdgeS001G007082P08LogY ^ 2) 5 1 = q11EdgeS001G007082P08LogH5 := by
  have hBridge1 : q11EdgeS001G007082P08LogY = N3.frac (-364831192409) (1834192063143) := rfl
  have hInt2 : (1834192063143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834192063143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364260524496774899038449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364831192409 : Int) * (-364831192409 : Int) * (3364260524496774899038449 : Int) = (133101798954572779223281 : Int) * 1834192063143 * 1834192063143 := rfl
  have hBridge6 : (q11EdgeS001G007082P08LogY * q11EdgeS001G007082P08LogY) = N3.frac (133101798954572779223281) (3364260524496774899038449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P08LogY ^ 2) = (q11EdgeS001G007082P08LogY * q11EdgeS001G007082P08LogY) := pow_two q11EdgeS001G007082P08LogY
  have hBridge8 : (q11EdgeS001G007082P08LogY ^ 2) = N3.frac (133101798954572779223281) (3364260524496774899038449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3364260524496774899038449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133101798954572779223281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3364260524496774899038449 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G007082P08LogY ^ 2) * q11EdgeS001G007082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G007082P08LogY ^ 2) * q11EdgeS001G007082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G007082P08LogY ^ 2) * q11EdgeS001G007082P08LogH6)) = q11EdgeS001G007082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P08LogY ^ 2) 5 0 q11EdgeS001G007082P08LogH6 q11EdgeS001G007082P08LogH5 q11EdgeS001G007082P08LogH6_exact hBridge32
theorem q11EdgeS001G007082P08LogH4_exact : hsum (q11EdgeS001G007082P08LogY ^ 2) 4 2 = q11EdgeS001G007082P08LogH4 := by
  have hBridge1 : q11EdgeS001G007082P08LogY = N3.frac (-364831192409) (1834192063143) := rfl
  have hInt2 : (1834192063143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834192063143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364260524496774899038449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364831192409 : Int) * (-364831192409 : Int) * (3364260524496774899038449 : Int) = (133101798954572779223281 : Int) * 1834192063143 * 1834192063143 := rfl
  have hBridge6 : (q11EdgeS001G007082P08LogY * q11EdgeS001G007082P08LogY) = N3.frac (133101798954572779223281) (3364260524496774899038449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P08LogY ^ 2) = (q11EdgeS001G007082P08LogY * q11EdgeS001G007082P08LogY) := pow_two q11EdgeS001G007082P08LogY
  have hBridge8 : (q11EdgeS001G007082P08LogY ^ 2) = N3.frac (133101798954572779223281) (3364260524496774899038449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P08LogH4 = N3.frac (4244975773339519878048052) (37006865769464523889422939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3364260524496774899038449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37006865769464523889422939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133101798954572779223281 : Int) * (1 : Int) * (37006865769464523889422939 : Int) = (133101798954572779223281 : Int) * 3364260524496774899038449 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G007082P08LogY ^ 2) * q11EdgeS001G007082P08LogH5) = N3.frac (133101798954572779223281) (37006865769464523889422939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37006865769464523889422939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37006865769464523889422939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37006865769464523889422939 + (133101798954572779223281 : Int) * 9) * (37006865769464523889422939 : Int) = (4244975773339519878048052 : Int) * 9 * 37006865769464523889422939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G007082P08LogY ^ 2) * q11EdgeS001G007082P08LogH5)) = N3.frac (4244975773339519878048052) (37006865769464523889422939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37006865769464523889422939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37006865769464523889422939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4244975773339519878048052 : Int) * 37006865769464523889422939 = (4244975773339519878048052 : Int) * 37006865769464523889422939 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G007082P08LogY ^ 2) * q11EdgeS001G007082P08LogH5)) = q11EdgeS001G007082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P08LogY ^ 2) 4 1 q11EdgeS001G007082P08LogH5 q11EdgeS001G007082P08LogH4 q11EdgeS001G007082P08LogH5_exact hBridge32
theorem q11EdgeS001G007082P08LogH3_exact : hsum (q11EdgeS001G007082P08LogY ^ 2) 3 3 = q11EdgeS001G007082P08LogH3 := by
  have hBridge1 : q11EdgeS001G007082P08LogY = N3.frac (-364831192409) (1834192063143) := rfl
  have hInt2 : (1834192063143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834192063143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364260524496774899038449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364831192409 : Int) * (-364831192409 : Int) * (3364260524496774899038449 : Int) = (133101798954572779223281 : Int) * 1834192063143 * 1834192063143 := rfl
  have hBridge6 : (q11EdgeS001G007082P08LogY * q11EdgeS001G007082P08LogY) = N3.frac (133101798954572779223281) (3364260524496774899038449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P08LogY ^ 2) = (q11EdgeS001G007082P08LogY * q11EdgeS001G007082P08LogY) := pow_two q11EdgeS001G007082P08LogY
  have hBridge8 : (q11EdgeS001G007082P08LogY ^ 2) = N3.frac (133101798954572779223281) (3364260524496774899038449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P08LogH3 = N3.frac (128455835027210946519415677353291457186501269271895) (871505163504923250421969955572869416183228085071277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P08LogH4 = N3.frac (4244975773339519878048052) (37006865769464523889422939) := rfl
  have hInt19 : (3364260524496774899038449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37006865769464523889422939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (124500737643560464345995707938981345169032583581611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133101798954572779223281 : Int) * (4244975773339519878048052 : Int) * (124500737643560464345995707938981345169032583581611 : Int) = (565013911950068881917138487758587431066955098612 : Int) * 3364260524496774899038449 * 37006865769464523889422939 := rfl
  have hBridge23 : ((q11EdgeS001G007082P08LogY ^ 2) * q11EdgeS001G007082P08LogH4) = N3.frac (565013911950068881917138487758587431066955098612) (124500737643560464345995707938981345169032583581611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124500737643560464345995707938981345169032583581611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (871505163504923250421969955572869416183228085071277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 124500737643560464345995707938981345169032583581611 + (565013911950068881917138487758587431066955098612 : Int) * 7) * (871505163504923250421969955572869416183228085071277 : Int) = (128455835027210946519415677353291457186501269271895 : Int) * 7 * 124500737643560464345995707938981345169032583581611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G007082P08LogY ^ 2) * q11EdgeS001G007082P08LogH4)) = N3.frac (128455835027210946519415677353291457186501269271895) (871505163504923250421969955572869416183228085071277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (871505163504923250421969955572869416183228085071277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (871505163504923250421969955572869416183228085071277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (128455835027210946519415677353291457186501269271895 : Int) * 871505163504923250421969955572869416183228085071277 = (128455835027210946519415677353291457186501269271895 : Int) * 871505163504923250421969955572869416183228085071277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G007082P08LogY ^ 2) * q11EdgeS001G007082P08LogH4)) = q11EdgeS001G007082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P08LogY ^ 2) 3 2 q11EdgeS001G007082P08LogH4 q11EdgeS001G007082P08LogH3 q11EdgeS001G007082P08LogH4_exact hBridge32
theorem q11EdgeS001G007082P08LogH2_exact : hsum (q11EdgeS001G007082P08LogY ^ 2) 2 4 = q11EdgeS001G007082P08LogH2 := by
  have hBridge1 : q11EdgeS001G007082P08LogY = N3.frac (-364831192409) (1834192063143) := rfl
  have hInt2 : (1834192063143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834192063143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364260524496774899038449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364831192409 : Int) * (-364831192409 : Int) * (3364260524496774899038449 : Int) = (133101798954572779223281 : Int) * 1834192063143 * 1834192063143 := rfl
  have hBridge6 : (q11EdgeS001G007082P08LogY * q11EdgeS001G007082P08LogY) = N3.frac (133101798954572779223281) (3364260524496774899038449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P08LogY ^ 2) = (q11EdgeS001G007082P08LogY * q11EdgeS001G007082P08LogY) := pow_two q11EdgeS001G007082P08LogY
  have hBridge8 : (q11EdgeS001G007082P08LogY ^ 2) = N3.frac (133101798954572779223281) (3364260524496774899038449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P08LogH2 = N3.frac (3017458932116388657437985648130968318921700927719692706583070509371443466848) (14659852092373603303280225498052825041941910058399221455036119880594642646865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P08LogH3 = N3.frac (128455835027210946519415677353291457186501269271895) (871505163504923250421969955572869416183228085071277) := rfl
  have hInt19 : (3364260524496774899038449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (871505163504923250421969955572869416183228085071277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2931970418474720660656045099610565008388382011679844291007223976118928529373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133101798954572779223281 : Int) * (128455835027210946519415677353291457186501269271895 : Int) * (2931970418474720660656045099610565008388382011679844291007223976118928529373 : Int) = (17097702728333599356388109704080662106663783207969683115169306650502987495 : Int) * 3364260524496774899038449 * 871505163504923250421969955572869416183228085071277 := rfl
  have hBridge23 : ((q11EdgeS001G007082P08LogY ^ 2) * q11EdgeS001G007082P08LogH3) = N3.frac (17097702728333599356388109704080662106663783207969683115169306650502987495) (2931970418474720660656045099610565008388382011679844291007223976118928529373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2931970418474720660656045099610565008388382011679844291007223976118928529373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14659852092373603303280225498052825041941910058399221455036119880594642646865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2931970418474720660656045099610565008388382011679844291007223976118928529373 + (17097702728333599356388109704080662106663783207969683115169306650502987495 : Int) * 5) * (14659852092373603303280225498052825041941910058399221455036119880594642646865 : Int) = (3017458932116388657437985648130968318921700927719692706583070509371443466848 : Int) * 5 * 2931970418474720660656045099610565008388382011679844291007223976118928529373 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G007082P08LogY ^ 2) * q11EdgeS001G007082P08LogH3)) = N3.frac (3017458932116388657437985648130968318921700927719692706583070509371443466848) (14659852092373603303280225498052825041941910058399221455036119880594642646865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14659852092373603303280225498052825041941910058399221455036119880594642646865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14659852092373603303280225498052825041941910058399221455036119880594642646865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3017458932116388657437985648130968318921700927719692706583070509371443466848 : Int) * 14659852092373603303280225498052825041941910058399221455036119880594642646865 = (3017458932116388657437985648130968318921700927719692706583070509371443466848 : Int) * 14659852092373603303280225498052825041941910058399221455036119880594642646865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G007082P08LogY ^ 2) * q11EdgeS001G007082P08LogH3)) = q11EdgeS001G007082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P08LogY ^ 2) 2 3 q11EdgeS001G007082P08LogH3 q11EdgeS001G007082P08LogH2 q11EdgeS001G007082P08LogH3_exact hBridge32
theorem q11EdgeS001G007082P08LogH1_exact : hsum (q11EdgeS001G007082P08LogY ^ 2) 1 5 = q11EdgeS001G007082P08LogH1 := by
  have hBridge1 : q11EdgeS001G007082P08LogY = N3.frac (-364831192409) (1834192063143) := rfl
  have hInt2 : (1834192063143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834192063143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364260524496774899038449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364831192409 : Int) * (-364831192409 : Int) * (3364260524496774899038449 : Int) = (133101798954572779223281 : Int) * 1834192063143 * 1834192063143 := rfl
  have hBridge6 : (q11EdgeS001G007082P08LogY * q11EdgeS001G007082P08LogY) = N3.frac (133101798954572779223281) (3364260524496774899038449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P08LogY ^ 2) = (q11EdgeS001G007082P08LogY * q11EdgeS001G007082P08LogY) := pow_two q11EdgeS001G007082P08LogY
  have hBridge8 : (q11EdgeS001G007082P08LogY ^ 2) = N3.frac (133101798954572779223281) (3364260524496774899038449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P08LogH1 = N3.frac (16841483108580889299917308169017673985244104791579146740010394942034576580826298189626267151568059083) (49319561689333961595969154457270131219184050557681031576677840948255743063493771291386436456764312385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P08LogH2 = N3.frac (3017458932116388657437985648130968318921700927719692706583070509371443466848) (14659852092373603303280225498052825041941910058399221455036119880594642646865) := rfl
  have hInt19 : (3364260524496774899038449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14659852092373603303280225498052825041941910058399221455036119880594642646865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49319561689333961595969154457270131219184050557681031576677840948255743063493771291386436456764312385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133101798954572779223281 : Int) * (3017458932116388657437985648130968318921700927719692706583070509371443466848 : Int) * (49319561689333961595969154457270131219184050557681031576677840948255743063493771291386436456764312385 : Int) = (401629212136235434594256683260963578849421272352136214451114625949328892995041092497454999313288288 : Int) * 3364260524496774899038449 * 14659852092373603303280225498052825041941910058399221455036119880594642646865 := rfl
  have hBridge23 : ((q11EdgeS001G007082P08LogY ^ 2) * q11EdgeS001G007082P08LogH2) = N3.frac (401629212136235434594256683260963578849421272352136214451114625949328892995041092497454999313288288) (49319561689333961595969154457270131219184050557681031576677840948255743063493771291386436456764312385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49319561689333961595969154457270131219184050557681031576677840948255743063493771291386436456764312385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (49319561689333961595969154457270131219184050557681031576677840948255743063493771291386436456764312385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49319561689333961595969154457270131219184050557681031576677840948255743063493771291386436456764312385 + (401629212136235434594256683260963578849421272352136214451114625949328892995041092497454999313288288 : Int) * 3) * (49319561689333961595969154457270131219184050557681031576677840948255743063493771291386436456764312385 : Int) = (16841483108580889299917308169017673985244104791579146740010394942034576580826298189626267151568059083 : Int) * 3 * 49319561689333961595969154457270131219184050557681031576677840948255743063493771291386436456764312385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G007082P08LogY ^ 2) * q11EdgeS001G007082P08LogH2)) = N3.frac (16841483108580889299917308169017673985244104791579146740010394942034576580826298189626267151568059083) (49319561689333961595969154457270131219184050557681031576677840948255743063493771291386436456764312385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49319561689333961595969154457270131219184050557681031576677840948255743063493771291386436456764312385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49319561689333961595969154457270131219184050557681031576677840948255743063493771291386436456764312385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16841483108580889299917308169017673985244104791579146740010394942034576580826298189626267151568059083 : Int) * 49319561689333961595969154457270131219184050557681031576677840948255743063493771291386436456764312385 = (16841483108580889299917308169017673985244104791579146740010394942034576580826298189626267151568059083 : Int) * 49319561689333961595969154457270131219184050557681031576677840948255743063493771291386436456764312385 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G007082P08LogY ^ 2) * q11EdgeS001G007082P08LogH2)) = q11EdgeS001G007082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P08LogY ^ 2) 1 4 q11EdgeS001G007082P08LogH2 q11EdgeS001G007082P08LogH1 q11EdgeS001G007082P08LogH2_exact hBridge32
theorem q11EdgeS001G007082P08LogH0_exact : hsum (q11EdgeS001G007082P08LogY ^ 2) 0 6 = q11EdgeS001G007082P08LogH0 := by
  have hBridge1 : q11EdgeS001G007082P08LogY = N3.frac (-364831192409) (1834192063143) := rfl
  have hInt2 : (1834192063143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834192063143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364260524496774899038449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364831192409 : Int) * (-364831192409 : Int) * (3364260524496774899038449 : Int) = (133101798954572779223281 : Int) * 1834192063143 * 1834192063143 := rfl
  have hBridge6 : (q11EdgeS001G007082P08LogY * q11EdgeS001G007082P08LogY) = N3.frac (133101798954572779223281) (3364260524496774899038449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P08LogY ^ 2) = (q11EdgeS001G007082P08LogY * q11EdgeS001G007082P08LogY) := pow_two q11EdgeS001G007082P08LogY
  have hBridge8 : (q11EdgeS001G007082P08LogY ^ 2) = N3.frac (133101798954572779223281) (3364260524496774899038449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P08LogH0 = N3.frac (168165486175724886060148456242650023441117335111637467430229468032883750793536840857275944264582216157685526143553724619002188) (165923854476909719128690499838753204267030080053480962370464035063379746220498417568652443285982477482021315987188955161890865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P08LogH1 = N3.frac (16841483108580889299917308169017673985244104791579146740010394942034576580826298189626267151568059083) (49319561689333961595969154457270131219184050557681031576677840948255743063493771291386436456764312385) := rfl
  have hInt19 : (3364260524496774899038449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49319561689333961595969154457270131219184050557681031576677840948255743063493771291386436456764312385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (165923854476909719128690499838753204267030080053480962370464035063379746220498417568652443285982477482021315987188955161890865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133101798954572779223281 : Int) * (16841483108580889299917308169017673985244104791579146740010394942034576580826298189626267151568059083 : Int) * (165923854476909719128690499838753204267030080053480962370464035063379746220498417568652443285982477482021315987188955161890865 : Int) = (2241631698815166931457956403896819174087255058156505059765432969504004573038423288623500978599738675664210156364769457111323 : Int) * 3364260524496774899038449 * 49319561689333961595969154457270131219184050557681031576677840948255743063493771291386436456764312385 := rfl
  have hBridge23 : ((q11EdgeS001G007082P08LogY ^ 2) * q11EdgeS001G007082P08LogH1) = N3.frac (2241631698815166931457956403896819174087255058156505059765432969504004573038423288623500978599738675664210156364769457111323) (165923854476909719128690499838753204267030080053480962370464035063379746220498417568652443285982477482021315987188955161890865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (165923854476909719128690499838753204267030080053480962370464035063379746220498417568652443285982477482021315987188955161890865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (165923854476909719128690499838753204267030080053480962370464035063379746220498417568652443285982477482021315987188955161890865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 165923854476909719128690499838753204267030080053480962370464035063379746220498417568652443285982477482021315987188955161890865 + (2241631698815166931457956403896819174087255058156505059765432969504004573038423288623500978599738675664210156364769457111323 : Int) * 1) * (165923854476909719128690499838753204267030080053480962370464035063379746220498417568652443285982477482021315987188955161890865 : Int) = (168165486175724886060148456242650023441117335111637467430229468032883750793536840857275944264582216157685526143553724619002188 : Int) * 1 * 165923854476909719128690499838753204267030080053480962370464035063379746220498417568652443285982477482021315987188955161890865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G007082P08LogY ^ 2) * q11EdgeS001G007082P08LogH1)) = N3.frac (168165486175724886060148456242650023441117335111637467430229468032883750793536840857275944264582216157685526143553724619002188) (165923854476909719128690499838753204267030080053480962370464035063379746220498417568652443285982477482021315987188955161890865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (165923854476909719128690499838753204267030080053480962370464035063379746220498417568652443285982477482021315987188955161890865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (165923854476909719128690499838753204267030080053480962370464035063379746220498417568652443285982477482021315987188955161890865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (168165486175724886060148456242650023441117335111637467430229468032883750793536840857275944264582216157685526143553724619002188 : Int) * 165923854476909719128690499838753204267030080053480962370464035063379746220498417568652443285982477482021315987188955161890865 = (168165486175724886060148456242650023441117335111637467430229468032883750793536840857275944264582216157685526143553724619002188 : Int) * 165923854476909719128690499838753204267030080053480962370464035063379746220498417568652443285982477482021315987188955161890865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G007082P08LogY ^ 2) * q11EdgeS001G007082P08LogH1)) = q11EdgeS001G007082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P08LogY ^ 2) 0 5 q11EdgeS001G007082P08LogH1 q11EdgeS001G007082P08LogH0 q11EdgeS001G007082P08LogH1_exact hBridge32
theorem q11EdgeS001G007082P08LogP0_exact : (q11EdgeS001G007082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G007082P08LogP0 := by
  have hBridge1 : q11EdgeS001G007082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G007082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G007082P08LogP1_exact : (q11EdgeS001G007082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G007082P08LogP1 := by
  have hBridge1 : q11EdgeS001G007082P08LogP1 = N3.frac (133101798954572779223281) (3364260524496774899038449) := rfl
  have hBridge2 : q11EdgeS001G007082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G007082P08LogY = N3.frac (-364831192409) (1834192063143) := rfl
  have hInt4 : (1834192063143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834192063143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3364260524496774899038449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364831192409 : Int) * (-364831192409 : Int) * (3364260524496774899038449 : Int) = (133101798954572779223281 : Int) * 1834192063143 * 1834192063143 := rfl
  have hBridge8 : (q11EdgeS001G007082P08LogY * q11EdgeS001G007082P08LogY) = N3.frac (133101798954572779223281) (3364260524496774899038449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P08LogY ^ 2) = (q11EdgeS001G007082P08LogY * q11EdgeS001G007082P08LogY) := pow_two q11EdgeS001G007082P08LogY
  have hBridge10 : (q11EdgeS001G007082P08LogY ^ 2) = N3.frac (133101798954572779223281) (3364260524496774899038449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3364260524496774899038449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3364260524496774899038449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (133101798954572779223281 : Int) * (3364260524496774899038449 : Int) = (133101798954572779223281 : Int) * 1 * 3364260524496774899038449 := rfl
  have hBridge15 : (q11EdgeS001G007082P08LogP0 * (q11EdgeS001G007082P08LogY ^ 2)) = N3.frac (133101798954572779223281) (3364260524496774899038449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3364260524496774899038449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3364260524496774899038449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133101798954572779223281 : Int) * 3364260524496774899038449 = (133101798954572779223281 : Int) * 3364260524496774899038449 := rfl
  have hBridge19 : (q11EdgeS001G007082P08LogP0 * (q11EdgeS001G007082P08LogY ^ 2)) = q11EdgeS001G007082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P08LogY ^ 2) 0 q11EdgeS001G007082P08LogP0 q11EdgeS001G007082P08LogP1 q11EdgeS001G007082P08LogP0_exact hBridge19
theorem q11EdgeS001G007082P08LogP2_exact : (q11EdgeS001G007082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G007082P08LogP2 := by
  have hBridge1 : q11EdgeS001G007082P08LogP2 = N3.frac (17716088884943511384160679952534770385652404961) (11318248876687314940545064358089213197184780325601) := rfl
  have hBridge2 : q11EdgeS001G007082P08LogP1 = N3.frac (133101798954572779223281) (3364260524496774899038449) := rfl
  have hBridge3 : q11EdgeS001G007082P08LogY = N3.frac (-364831192409) (1834192063143) := rfl
  have hInt4 : (1834192063143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834192063143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3364260524496774899038449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364831192409 : Int) * (-364831192409 : Int) * (3364260524496774899038449 : Int) = (133101798954572779223281 : Int) * 1834192063143 * 1834192063143 := rfl
  have hBridge8 : (q11EdgeS001G007082P08LogY * q11EdgeS001G007082P08LogY) = N3.frac (133101798954572779223281) (3364260524496774899038449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P08LogY ^ 2) = (q11EdgeS001G007082P08LogY * q11EdgeS001G007082P08LogY) := pow_two q11EdgeS001G007082P08LogY
  have hBridge10 : (q11EdgeS001G007082P08LogY ^ 2) = N3.frac (133101798954572779223281) (3364260524496774899038449) := hBridge9.trans hBridge8
  have hInt11 : (3364260524496774899038449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3364260524496774899038449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11318248876687314940545064358089213197184780325601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133101798954572779223281 : Int) * (133101798954572779223281 : Int) * (11318248876687314940545064358089213197184780325601 : Int) = (17716088884943511384160679952534770385652404961 : Int) * 3364260524496774899038449 * 3364260524496774899038449 := rfl
  have hBridge15 : (q11EdgeS001G007082P08LogP1 * (q11EdgeS001G007082P08LogY ^ 2)) = N3.frac (17716088884943511384160679952534770385652404961) (11318248876687314940545064358089213197184780325601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11318248876687314940545064358089213197184780325601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11318248876687314940545064358089213197184780325601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17716088884943511384160679952534770385652404961 : Int) * 11318248876687314940545064358089213197184780325601 = (17716088884943511384160679952534770385652404961 : Int) * 11318248876687314940545064358089213197184780325601 := rfl
  have hBridge19 : (q11EdgeS001G007082P08LogP1 * (q11EdgeS001G007082P08LogY ^ 2)) = q11EdgeS001G007082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P08LogY ^ 2) 1 q11EdgeS001G007082P08LogP1 q11EdgeS001G007082P08LogP2 q11EdgeS001G007082P08LogP1_exact hBridge19
theorem q11EdgeS001G007082P08LogP3_exact : (q11EdgeS001G007082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G007082P08LogP3 := by
  have hBridge1 : q11EdgeS001G007082P08LogP3 = N3.frac (2358043301025092697532460184900401606034973144974253876134011251097041) (38077537902269099489039546748189155953095870281556419363730181508038032849) := rfl
  have hBridge2 : q11EdgeS001G007082P08LogP2 = N3.frac (17716088884943511384160679952534770385652404961) (11318248876687314940545064358089213197184780325601) := rfl
  have hBridge3 : q11EdgeS001G007082P08LogY = N3.frac (-364831192409) (1834192063143) := rfl
  have hInt4 : (1834192063143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834192063143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3364260524496774899038449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364831192409 : Int) * (-364831192409 : Int) * (3364260524496774899038449 : Int) = (133101798954572779223281 : Int) * 1834192063143 * 1834192063143 := rfl
  have hBridge8 : (q11EdgeS001G007082P08LogY * q11EdgeS001G007082P08LogY) = N3.frac (133101798954572779223281) (3364260524496774899038449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P08LogY ^ 2) = (q11EdgeS001G007082P08LogY * q11EdgeS001G007082P08LogY) := pow_two q11EdgeS001G007082P08LogY
  have hBridge10 : (q11EdgeS001G007082P08LogY ^ 2) = N3.frac (133101798954572779223281) (3364260524496774899038449) := hBridge9.trans hBridge8
  have hInt11 : (11318248876687314940545064358089213197184780325601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3364260524496774899038449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38077537902269099489039546748189155953095870281556419363730181508038032849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17716088884943511384160679952534770385652404961 : Int) * (133101798954572779223281 : Int) * (38077537902269099489039546748189155953095870281556419363730181508038032849 : Int) = (2358043301025092697532460184900401606034973144974253876134011251097041 : Int) * 11318248876687314940545064358089213197184780325601 * 3364260524496774899038449 := rfl
  have hBridge15 : (q11EdgeS001G007082P08LogP2 * (q11EdgeS001G007082P08LogY ^ 2)) = N3.frac (2358043301025092697532460184900401606034973144974253876134011251097041) (38077537902269099489039546748189155953095870281556419363730181508038032849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38077537902269099489039546748189155953095870281556419363730181508038032849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38077537902269099489039546748189155953095870281556419363730181508038032849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2358043301025092697532460184900401606034973144974253876134011251097041 : Int) * 38077537902269099489039546748189155953095870281556419363730181508038032849 = (2358043301025092697532460184900401606034973144974253876134011251097041 : Int) * 38077537902269099489039546748189155953095870281556419363730181508038032849 := rfl
  have hBridge19 : (q11EdgeS001G007082P08LogP2 * (q11EdgeS001G007082P08LogY ^ 2)) = q11EdgeS001G007082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P08LogY ^ 2) 2 q11EdgeS001G007082P08LogP2 q11EdgeS001G007082P08LogP3 q11EdgeS001G007082P08LogP2_exact hBridge19
theorem q11EdgeS001G007082P08LogP4_exact : (q11EdgeS001G007082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G007082P08LogP4 := by
  have hBridge1 : q11EdgeS001G007082P08LogP4 = N3.frac (313859805379219028546603165286006588690318018311401911807444431249006905673765392203137411521) (128102757634633666483036764824078262906971559890080601497864521943521410554529276081523211576011201) := rfl
  have hBridge2 : q11EdgeS001G007082P08LogP3 = N3.frac (2358043301025092697532460184900401606034973144974253876134011251097041) (38077537902269099489039546748189155953095870281556419363730181508038032849) := rfl
  have hBridge3 : q11EdgeS001G007082P08LogY = N3.frac (-364831192409) (1834192063143) := rfl
  have hInt4 : (1834192063143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834192063143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3364260524496774899038449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364831192409 : Int) * (-364831192409 : Int) * (3364260524496774899038449 : Int) = (133101798954572779223281 : Int) * 1834192063143 * 1834192063143 := rfl
  have hBridge8 : (q11EdgeS001G007082P08LogY * q11EdgeS001G007082P08LogY) = N3.frac (133101798954572779223281) (3364260524496774899038449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P08LogY ^ 2) = (q11EdgeS001G007082P08LogY * q11EdgeS001G007082P08LogY) := pow_two q11EdgeS001G007082P08LogY
  have hBridge10 : (q11EdgeS001G007082P08LogY ^ 2) = N3.frac (133101798954572779223281) (3364260524496774899038449) := hBridge9.trans hBridge8
  have hInt11 : (38077537902269099489039546748189155953095870281556419363730181508038032849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3364260524496774899038449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (128102757634633666483036764824078262906971559890080601497864521943521410554529276081523211576011201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2358043301025092697532460184900401606034973144974253876134011251097041 : Int) * (133101798954572779223281 : Int) * (128102757634633666483036764824078262906971559890080601497864521943521410554529276081523211576011201 : Int) = (313859805379219028546603165286006588690318018311401911807444431249006905673765392203137411521 : Int) * 38077537902269099489039546748189155953095870281556419363730181508038032849 * 3364260524496774899038449 := rfl
  have hBridge15 : (q11EdgeS001G007082P08LogP3 * (q11EdgeS001G007082P08LogY ^ 2)) = N3.frac (313859805379219028546603165286006588690318018311401911807444431249006905673765392203137411521) (128102757634633666483036764824078262906971559890080601497864521943521410554529276081523211576011201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (128102757634633666483036764824078262906971559890080601497864521943521410554529276081523211576011201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (128102757634633666483036764824078262906971559890080601497864521943521410554529276081523211576011201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (313859805379219028546603165286006588690318018311401911807444431249006905673765392203137411521 : Int) * 128102757634633666483036764824078262906971559890080601497864521943521410554529276081523211576011201 = (313859805379219028546603165286006588690318018311401911807444431249006905673765392203137411521 : Int) * 128102757634633666483036764824078262906971559890080601497864521943521410554529276081523211576011201 := rfl
  have hBridge19 : (q11EdgeS001G007082P08LogP3 * (q11EdgeS001G007082P08LogY ^ 2)) = q11EdgeS001G007082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P08LogY ^ 2) 3 q11EdgeS001G007082P08LogP3 q11EdgeS001G007082P08LogP4 q11EdgeS001G007082P08LogP3_exact hBridge19
theorem q11EdgeS001G007082P08LogP5_exact : (q11EdgeS001G007082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G007082P08LogP5 := by
  have hBridge1 : q11EdgeS001G007082P08LogP5 = N3.frac (41775304715506151242685396226347379604701533955696196624858991370863478755311538125319379449628836728976311240820401) (430971050589375893840754545035722608485792415723327174988218272891895444728567318360136216327227214239016405161529753667249) := rfl
  have hBridge2 : q11EdgeS001G007082P08LogP4 = N3.frac (313859805379219028546603165286006588690318018311401911807444431249006905673765392203137411521) (128102757634633666483036764824078262906971559890080601497864521943521410554529276081523211576011201) := rfl
  have hBridge3 : q11EdgeS001G007082P08LogY = N3.frac (-364831192409) (1834192063143) := rfl
  have hInt4 : (1834192063143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834192063143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3364260524496774899038449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364831192409 : Int) * (-364831192409 : Int) * (3364260524496774899038449 : Int) = (133101798954572779223281 : Int) * 1834192063143 * 1834192063143 := rfl
  have hBridge8 : (q11EdgeS001G007082P08LogY * q11EdgeS001G007082P08LogY) = N3.frac (133101798954572779223281) (3364260524496774899038449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P08LogY ^ 2) = (q11EdgeS001G007082P08LogY * q11EdgeS001G007082P08LogY) := pow_two q11EdgeS001G007082P08LogY
  have hBridge10 : (q11EdgeS001G007082P08LogY ^ 2) = N3.frac (133101798954572779223281) (3364260524496774899038449) := hBridge9.trans hBridge8
  have hInt11 : (128102757634633666483036764824078262906971559890080601497864521943521410554529276081523211576011201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3364260524496774899038449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (430971050589375893840754545035722608485792415723327174988218272891895444728567318360136216327227214239016405161529753667249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (313859805379219028546603165286006588690318018311401911807444431249006905673765392203137411521 : Int) * (133101798954572779223281 : Int) * (430971050589375893840754545035722608485792415723327174988218272891895444728567318360136216327227214239016405161529753667249 : Int) = (41775304715506151242685396226347379604701533955696196624858991370863478755311538125319379449628836728976311240820401 : Int) * 128102757634633666483036764824078262906971559890080601497864521943521410554529276081523211576011201 * 3364260524496774899038449 := rfl
  have hBridge15 : (q11EdgeS001G007082P08LogP4 * (q11EdgeS001G007082P08LogY ^ 2)) = N3.frac (41775304715506151242685396226347379604701533955696196624858991370863478755311538125319379449628836728976311240820401) (430971050589375893840754545035722608485792415723327174988218272891895444728567318360136216327227214239016405161529753667249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (430971050589375893840754545035722608485792415723327174988218272891895444728567318360136216327227214239016405161529753667249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (430971050589375893840754545035722608485792415723327174988218272891895444728567318360136216327227214239016405161529753667249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41775304715506151242685396226347379604701533955696196624858991370863478755311538125319379449628836728976311240820401 : Int) * 430971050589375893840754545035722608485792415723327174988218272891895444728567318360136216327227214239016405161529753667249 = (41775304715506151242685396226347379604701533955696196624858991370863478755311538125319379449628836728976311240820401 : Int) * 430971050589375893840754545035722608485792415723327174988218272891895444728567318360136216327227214239016405161529753667249 := rfl
  have hBridge19 : (q11EdgeS001G007082P08LogP4 * (q11EdgeS001G007082P08LogY ^ 2)) = q11EdgeS001G007082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P08LogY ^ 2) 4 q11EdgeS001G007082P08LogP4 q11EdgeS001G007082P08LogP5 q11EdgeS001G007082P08LogP4_exact hBridge19
theorem q11EdgeS001G007082P08LogP6_exact : (q11EdgeS001G007082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G007082P08LogP6 := by
  have hBridge1 : q11EdgeS001G007082P08LogP6 = N3.frac (5560368209509315935641503581576682252092872546304150111699407743012284189484078771968523088005134449222311283369569908182426172625998955681) (1449898892698739853590696764297148216479254060801211089578895002476536829492690726083561287799840982558642920158528689407908006204074159081603056801) := rfl
  have hBridge2 : q11EdgeS001G007082P08LogP5 = N3.frac (41775304715506151242685396226347379604701533955696196624858991370863478755311538125319379449628836728976311240820401) (430971050589375893840754545035722608485792415723327174988218272891895444728567318360136216327227214239016405161529753667249) := rfl
  have hBridge3 : q11EdgeS001G007082P08LogY = N3.frac (-364831192409) (1834192063143) := rfl
  have hInt4 : (1834192063143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834192063143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3364260524496774899038449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364831192409 : Int) * (-364831192409 : Int) * (3364260524496774899038449 : Int) = (133101798954572779223281 : Int) * 1834192063143 * 1834192063143 := rfl
  have hBridge8 : (q11EdgeS001G007082P08LogY * q11EdgeS001G007082P08LogY) = N3.frac (133101798954572779223281) (3364260524496774899038449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P08LogY ^ 2) = (q11EdgeS001G007082P08LogY * q11EdgeS001G007082P08LogY) := pow_two q11EdgeS001G007082P08LogY
  have hBridge10 : (q11EdgeS001G007082P08LogY ^ 2) = N3.frac (133101798954572779223281) (3364260524496774899038449) := hBridge9.trans hBridge8
  have hInt11 : (430971050589375893840754545035722608485792415723327174988218272891895444728567318360136216327227214239016405161529753667249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3364260524496774899038449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1449898892698739853590696764297148216479254060801211089578895002476536829492690726083561287799840982558642920158528689407908006204074159081603056801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41775304715506151242685396226347379604701533955696196624858991370863478755311538125319379449628836728976311240820401 : Int) * (133101798954572779223281 : Int) * (1449898892698739853590696764297148216479254060801211089578895002476536829492690726083561287799840982558642920158528689407908006204074159081603056801 : Int) = (5560368209509315935641503581576682252092872546304150111699407743012284189484078771968523088005134449222311283369569908182426172625998955681 : Int) * 430971050589375893840754545035722608485792415723327174988218272891895444728567318360136216327227214239016405161529753667249 * 3364260524496774899038449 := rfl
  have hBridge15 : (q11EdgeS001G007082P08LogP5 * (q11EdgeS001G007082P08LogY ^ 2)) = N3.frac (5560368209509315935641503581576682252092872546304150111699407743012284189484078771968523088005134449222311283369569908182426172625998955681) (1449898892698739853590696764297148216479254060801211089578895002476536829492690726083561287799840982558642920158528689407908006204074159081603056801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1449898892698739853590696764297148216479254060801211089578895002476536829492690726083561287799840982558642920158528689407908006204074159081603056801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1449898892698739853590696764297148216479254060801211089578895002476536829492690726083561287799840982558642920158528689407908006204074159081603056801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5560368209509315935641503581576682252092872546304150111699407743012284189484078771968523088005134449222311283369569908182426172625998955681 : Int) * 1449898892698739853590696764297148216479254060801211089578895002476536829492690726083561287799840982558642920158528689407908006204074159081603056801 = (5560368209509315935641503581576682252092872546304150111699407743012284189484078771968523088005134449222311283369569908182426172625998955681 : Int) * 1449898892698739853590696764297148216479254060801211089578895002476536829492690726083561287799840982558642920158528689407908006204074159081603056801 := rfl
  have hBridge19 : (q11EdgeS001G007082P08LogP5 * (q11EdgeS001G007082P08LogY ^ 2)) = q11EdgeS001G007082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P08LogY ^ 2) 5 q11EdgeS001G007082P08LogP5 q11EdgeS001G007082P08LogP6 q11EdgeS001G007082P08LogP5_exact hBridge19
def q11EdgeS001G007082P08LogPositive : QI := ⟨((318815949043 : Rat) / 1099511627776), ((318815952539 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G007082P08LogPositive_exact : logPos q11EdgeS001G007082P08LogArgument q11EdgeS001G007082P08LogK = q11EdgeS001G007082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G007082P08LogArgument q11EdgeS001G007082P08LogK q11EdgeS001G007082P08LogDown q11EdgeS001G007082P08LogUp q11EdgeS001G007082P08LogY q11EdgeS001G007082P08LogH0 q11EdgeS001G007082P08LogP6 q11EdgeS001G007082P08LogPositive
    q11EdgeS001G007082P08LogDown_exact q11EdgeS001G007082P08LogUp_exact q11EdgeS001G007082P08LogY_exact q11EdgeS001G007082P08LogH0_exact q11EdgeS001G007082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P08LogDown = N3.frac (734680435367) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G007082P08LogUp = N3.frac (91835054421) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G007082P08LogY = N3.frac (-364831192409) (1834192063143) := rfl
  have hBridge7 : q11EdgeS001G007082P08LogH0 = N3.frac (168165486175724886060148456242650023441117335111637467430229468032883750793536840857275944264582216157685526143553724619002188) (165923854476909719128690499838753204267030080053480962370464035063379746220498417568652443285982477482021315987188955161890865) := rfl
  have hBridge8 : q11EdgeS001G007082P08LogP6 = N3.frac (5560368209509315935641503581576682252092872546304150111699407743012284189484078771968523088005134449222311283369569908182426172625998955681) (1449898892698739853590696764297148216479254060801211089578895002476536829492690726083561287799840982558642920158528689407908006204074159081603056801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (734680435367 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 734680435366 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G007082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1834192063143 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1834192063142 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-364831192409 : Int) * 1 < (0 : Int) * 1834192063143 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364831192408 rfl
  have hBridge16 : q11EdgeS001G007082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G007082P08LogY) = N3.frac (364831192409) (1834192063143) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-364831192409) (1834192063143))
  have hInt18 : (1834192063143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (165923854476909719128690499838753204267030080053480962370464035063379746220498417568652443285982477482021315987188955161890865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (304336216967641934783601480223146648559346013626534698149154576359181189486655749118013342793023998744495217260446039425371125243354888695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-364831192409 : Int) * (168165486175724886060148456242650023441117335111637467430229468032883750793536840857275944264582216157685526143553724619002188 : Int) * (304336216967641934783601480223146648559346013626534698149154576359181189486655749118013342793023998744495217260446039425371125243354888695 : Int) = (-61352014843528915491259623386566567894094638768059140375091517834926726424886445620430852529598954507024196872593248661503787467819990892 : Int) * 1834192063143 * 165923854476909719128690499838753204267030080053480962370464035063379746220498417568652443285982477482021315987188955161890865 := rfl
  have hBridge22 : (q11EdgeS001G007082P08LogY * q11EdgeS001G007082P08LogH0) = N3.frac (-61352014843528915491259623386566567894094638768059140375091517834926726424886445620430852529598954507024196872593248661503787467819990892) (304336216967641934783601480223146648559346013626534698149154576359181189486655749118013342793023998744495217260446039425371125243354888695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (304336216967641934783601480223146648559346013626534698149154576359181189486655749118013342793023998744495217260446039425371125243354888695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (304336216967641934783601480223146648559346013626534698149154576359181189486655749118013342793023998744495217260446039425371125243354888695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-61352014843528915491259623386566567894094638768059140375091517834926726424886445620430852529598954507024196872593248661503787467819990892 : Int) * (304336216967641934783601480223146648559346013626534698149154576359181189486655749118013342793023998744495217260446039425371125243354888695 : Int) = (-122704029687057830982519246773133135788189277536118280750183035669853452849772891240861705059197909014048393745186497323007574935639981784 : Int) * 1 * 304336216967641934783601480223146648559346013626534698149154576359181189486655749118013342793023998744495217260446039425371125243354888695 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G007082P08LogY * q11EdgeS001G007082P08LogH0)) = N3.frac (-122704029687057830982519246773133135788189277536118280750183035669853452849772891240861705059197909014048393745186497323007574935639981784) (304336216967641934783601480223146648559346013626534698149154576359181189486655749118013342793023998744495217260446039425371125243354888695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1834192063143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1449898892698739853590696764297148216479254060801211089578895002476536829492690726083561287799840982558642920158528689407908006204074159081603056801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2659393041347852831213757854777080669495345797438634131987764411662611181736822412913629962686476327026561536711801961452446636998998425738058300849601607585543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (364831192409 : Int) * (5560368209509315935641503581576682252092872546304150111699407743012284189484078771968523088005134449222311283369569908182426172625998955681 : Int) * (2659393041347852831213757854777080669495345797438634131987764411662611181736822412913629962686476327026561536711801961452446636998998425738058300849601607585543 : Int) = (2028595764108380065593995254016265190301150226878203151236625468262259078384254556898160682411560046224139288238695281027679186457753273795887974625529 : Int) * 1834192063143 * 1449898892698739853590696764297148216479254060801211089578895002476536829492690726083561287799840982558642920158528689407908006204074159081603056801 := rfl
  have hBridge32 : ((-q11EdgeS001G007082P08LogY) * q11EdgeS001G007082P08LogP6) = N3.frac (2028595764108380065593995254016265190301150226878203151236625468262259078384254556898160682411560046224139288238695281027679186457753273795887974625529) (2659393041347852831213757854777080669495345797438634131987764411662611181736822412913629962686476327026561536711801961452446636998998425738058300849601607585543) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1834192063143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1834192063143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3364260524496774899038449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-364831192409 : Int) * (-364831192409 : Int) * (3364260524496774899038449 : Int) = (133101798954572779223281 : Int) * 1834192063143 * 1834192063143 := rfl
  have hBridge37 : (q11EdgeS001G007082P08LogY * q11EdgeS001G007082P08LogY) = N3.frac (133101798954572779223281) (3364260524496774899038449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G007082P08LogY ^ 2) = (q11EdgeS001G007082P08LogY * q11EdgeS001G007082P08LogY) := pow_two q11EdgeS001G007082P08LogY
  have hBridge39 : (q11EdgeS001G007082P08LogY ^ 2) = N3.frac (133101798954572779223281) (3364260524496774899038449) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3364260524496774899038449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3364260524496774899038449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3364260524496774899038449 - (133101798954572779223281 : Int) * 1) * (3364260524496774899038449 : Int) = (3231158725542202119815168 : Int) * 1 * 3364260524496774899038449 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G007082P08LogY ^ 2)) = N3.frac (3231158725542202119815168) (3364260524496774899038449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2659393041347852831213757854777080669495345797438634131987764411662611181736822412913629962686476327026561536711801961452446636998998425738058300849601607585543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3364260524496774899038449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2554178241437664992800777315667383143296740543767569336351213298639114442719562022286353632464604602356749241888008444346789071216859585488092089913800682110976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3231158725542202119815168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2028595764108380065593995254016265190301150226878203151236625468262259078384254556898160682411560046224139288238695281027679186457753273795887974625529 : Int) * 3364260524496774899038449 * (2554178241437664992800777315667383143296740543767569336351213298639114442719562022286353632464604602356749241888008444346789071216859585488092089913800682110976 : Int) = (2028595764108380065593995254016265190301150226878203151236625468262259078384254556898160682411560046224139288238695281027679186457753273795887974625529 : Int) * 2659393041347852831213757854777080669495345797438634131987764411662611181736822412913629962686476327026561536711801961452446636998998425738058300849601607585543 * (3231158725542202119815168 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G007082P08LogY) * q11EdgeS001G007082P08LogP6) / ((1 : Rat) - (q11EdgeS001G007082P08LogY ^ 2))) = N3.frac (2028595764108380065593995254016265190301150226878203151236625468262259078384254556898160682411560046224139288238695281027679186457753273795887974625529) (2554178241437664992800777315667383143296740543767569336351213298639114442719562022286353632464604602356749241888008444346789071216859585488092089913800682110976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2554178241437664992800777315667383143296740543767569336351213298639114442719562022286353632464604602356749241888008444346789071216859585488092089913800682110976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1277089120718832496400388657833691571648370271883784668175606649319557221359781011143176816232302301178374620944004222173394535608429792744046044956900341055488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2028595764108380065593995254016265190301150226878203151236625468262259078384254556898160682411560046224139288238695281027679186457753273795887974625529 : Int) * (1277089120718832496400388657833691571648370271883784668175606649319557221359781011143176816232302301178374620944004222173394535608429792744046044956900341055488 : Int) = (2028595764108380065593995254016265190301150226878203151236625468262259078384254556898160682411560046224139288238695281027679186457753273795887974625529 : Int) * 1 * 2554178241437664992800777315667383143296740543767569336351213298639114442719562022286353632464604602356749241888008444346789071216859585488092089913800682110976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G007082P08LogY) * q11EdgeS001G007082P08LogP6) / ((1 : Rat) - (q11EdgeS001G007082P08LogY ^ 2)))) = N3.frac (2028595764108380065593995254016265190301150226878203151236625468262259078384254556898160682411560046224139288238695281027679186457753273795887974625529) (1277089120718832496400388657833691571648370271883784668175606649319557221359781011143176816232302301178374620944004222173394535608429792744046044956900341055488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G007082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G007082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G007082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G007082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((91835054421 : Int) * 1099511627776 - (734680435367 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G007082P08LogUp - q11EdgeS001G007082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734680435367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (734680435367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (734680435367 : Int) = (1 : Int) * 1099511627776 * (734680435367 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G007082P08LogUp - q11EdgeS001G007082P08LogDown) / q11EdgeS001G007082P08LogDown) = N3.frac (1) (734680435367) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (304336216967641934783601480223146648559346013626534698149154576359181189486655749118013342793023998744495217260446039425371125243354888695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1277089120718832496400388657833691571648370271883784668175606649319557221359781011143176816232302301178374620944004222173394535608429792744046044956900341055488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (491679311476750511114149633265971255084622554675257097247608559988029530223515689290123074249436385953674229063441625536756896209245470206457727308406631306362880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-122704029687057830982519246773133135788189277536118280750183035669853452849772891240861705059197909014048393745186497323007574935639981784 : Int) * 1277089120718832496400388657833691571648370271883784668175606649319557221359781011143176816232302301178374620944004222173394535608429792744046044956900341055488 - (2028595764108380065593995254016265190301150226878203151236625468262259078384254556898160682411560046224139288238695281027679186457753273795887974625529 : Int) * 304336216967641934783601480223146648559346013626534698149154576359181189486655749118013342793023998744495217260446039425371125243354888695) * (491679311476750511114149633265971255084622554675257097247608559988029530223515689290123074249436385953674229063441625536756896209245470206457727308406631306362880 : Int) = (-198238098872272526764190549252509459203088340220596556830759497675891716234735806766399466692091557372740365856032255236785350658448067702819705906187856714278521 : Int) * 304336216967641934783601480223146648559346013626534698149154576359181189486655749118013342793023998744495217260446039425371125243354888695 * 1277089120718832496400388657833691571648370271883784668175606649319557221359781011143176816232302301178374620944004222173394535608429792744046044956900341055488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G007082P08LogY * q11EdgeS001G007082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G007082P08LogY) * q11EdgeS001G007082P08LogP6) / ((1 : Rat) - (q11EdgeS001G007082P08LogY ^ 2))))) = N3.frac (-198238098872272526764190549252509459203088340220596556830759497675891716234735806766399466692091557372740365856032255236785350658448067702819705906187856714278521) (491679311476750511114149633265971255084622554675257097247608559988029530223515689290123074249436385953674229063441625536756896209245470206457727308406631306362880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G007082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (491679311476750511114149633265971255084622554675257097247608559988029530223515689290123074249436385953674229063441625536756896209245470206457727308406631306362880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (46890193126368571387686694456669927128278975932622632717858177183917000791884964875232989716476095767371580988258516839671792622494265576024792414513266688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-198238098872272526764190549252509459203088340220596556830759497675891716234735806766399466692091557372740365856032255236785350658448067702819705906187856714278521 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 491679311476750511114149633265971255084622554675257097247608559988029530223515689290123074249436385953674229063441625536756896209245470206457727308406631306362880) * (46890193126368571387686694456669927128278975932622632717858177183917000791884964875232989716476095767371580988258516839671792622494265576024792414513266688000000000000000000000 : Int) = (13596346818684792497341872338424503328879336891397526435632703084565088327618967444223898876757420352273221857896299116094725935806265721621989703913099008394526203229370285271 : Int) * 491679311476750511114149633265971255084622554675257097247608559988029530223515689290123074249436385953674229063441625536756896209245470206457727308406631306362880 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G007082P08LogY * q11EdgeS001G007082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G007082P08LogY) * q11EdgeS001G007082P08LogP6) / ((1 : Rat) - (q11EdgeS001G007082P08LogY ^ 2))))) + ((q11EdgeS001G007082P08LogK : Rat) * L2.lo)) = N3.frac (13596346818684792497341872338424503328879336891397526435632703084565088327618967444223898876757420352273221857896299116094725935806265721621989703913099008394526203229370285271) (46890193126368571387686694456669927128278975932622632717858177183917000791884964875232989716476095767371580988258516839671792622494265576024792414513266688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (304336216967641934783601480223146648559346013626534698149154576359181189486655749118013342793023998744495217260446039425371125243354888695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1277089120718832496400388657833691571648370271883784668175606649319557221359781011143176816232302301178374620944004222173394535608429792744046044956900341055488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (163893103825583503704716544421990418361540851558419032415869519996009843407838563096707691416478795317891409687813875178918965403081823402152575769468877102120960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-122704029687057830982519246773133135788189277536118280750183035669853452849772891240861705059197909014048393745186497323007574935639981784 : Int) * 1277089120718832496400388657833691571648370271883784668175606649319557221359781011143176816232302301178374620944004222173394535608429792744046044956900341055488 + (2028595764108380065593995254016265190301150226878203151236625468262259078384254556898160682411560046224139288238695281027679186457753273795887974625529 : Int) * 304336216967641934783601480223146648559346013626534698149154576359181189486655749118013342793023998744495217260446039425371125243354888695) * (163893103825583503704716544421990418361540851558419032415869519996009843407838563096707691416478795317891409687813875178918965403081823402152575769468877102120960 : Int) = (-66079365770084596133579299581711037870188047896236960711514357074563368557598772136841152626835943971946376754481667764329994755711698043449895027784705417540397 : Int) * 304336216967641934783601480223146648559346013626534698149154576359181189486655749118013342793023998744495217260446039425371125243354888695 * 1277089120718832496400388657833691571648370271883784668175606649319557221359781011143176816232302301178374620944004222173394535608429792744046044956900341055488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G007082P08LogY * q11EdgeS001G007082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082P08LogY) * q11EdgeS001G007082P08LogP6) / ((1 : Rat) - (q11EdgeS001G007082P08LogY ^ 2))))) = N3.frac (-66079365770084596133579299581711037870188047896236960711514357074563368557598772136841152626835943971946376754481667764329994755711698043449895027784705417540397) (163893103825583503704716544421990418361540851558419032415869519996009843407838563096707691416478795317891409687813875178918965403081823402152575769468877102120960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (163893103825583503704716544421990418361540851558419032415869519996009843407838563096707691416478795317891409687813875178918965403081823402152575769468877102120960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734680435367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (163893103825583503704716544421990418361540851558419032415869519996009843407838563096707691416478795317891409687813875178918965403081823402152575769468877102120960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-66079365770084596133579299581711037870188047896236960711514357074563368557598772136841152626835943971946376754481667764329994755711698043449895027784705417540397 : Int) * 734680435367 + (1 : Int) * 163893103825583503704716544421990418361540851558419032415869519996009843407838563096707691416478795317891409687813875178918965403081823402152575769468877102120960) * (163893103825583503704716544421990418361540851558419032415869519996009843407838563096707691416478795317891409687813875178918965403081823402152575769468877102120960 : Int) = (-66079365769861515327373111652088214071633491200723463684327338512624620715804823471977824119807080287374613491070339419897008224946096658390408429253847583945517 : Int) * 163893103825583503704716544421990418361540851558419032415869519996009843407838563096707691416478795317891409687813875178918965403081823402152575769468877102120960 * 734680435367 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G007082P08LogY * q11EdgeS001G007082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082P08LogY) * q11EdgeS001G007082P08LogP6) / ((1 : Rat) - (q11EdgeS001G007082P08LogY ^ 2))))) + ((q11EdgeS001G007082P08LogUp - q11EdgeS001G007082P08LogDown) / q11EdgeS001G007082P08LogDown)) = N3.frac (-66079365769861515327373111652088214071633491200723463684327338512624620715804823471977824119807080287374613491070339419897008224946096658390408429253847583945517) (163893103825583503704716544421990418361540851558419032415869519996009843407838563096707691416478795317891409687813875178918965403081823402152575769468877102120960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G007082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (163893103825583503704716544421990418361540851558419032415869519996009843407838563096707691416478795317891409687813875178918965403081823402152575769468877102120960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (15630064375456190462562231485556642376092991977540877572619392394639000263961654958410996572158698589123860329419505613223930874164755192008264138171088896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-66079365769861515327373111652088214071633491200723463684327338512624620715804823471977824119807080287374613491070339419897008224946096658390408429253847583945517 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 163893103825583503704716544421990418361540851558419032415869519996009843407838563096707691416478795317891409687813875178918965403081823402152575769468877102120960) * (15630064375456190462562231485556642376092991977540877572619392394639000263961654958410996572158698589123860329419505613223930874164755192008264138171088896000000000000000000000 : Int) = (4532115655904777226749750928849528234009164551227336369532333291012520210481732971776301503144636797363252871377479895993214722992996476692842873647669998515809847770780194403 : Int) * 163893103825583503704716544421990418361540851558419032415869519996009843407838563096707691416478795317891409687813875178918965403081823402152575769468877102120960 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G007082P08LogY * q11EdgeS001G007082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082P08LogY) * q11EdgeS001G007082P08LogP6) / ((1 : Rat) - (q11EdgeS001G007082P08LogY ^ 2))))) + ((q11EdgeS001G007082P08LogUp - q11EdgeS001G007082P08LogDown) / q11EdgeS001G007082P08LogDown)) + ((q11EdgeS001G007082P08LogK : Rat) * L2.hi)) = N3.frac (4532115655904777226749750928849528234009164551227336369532333291012520210481732971776301503144636797363252871377479895993214722992996476692842873647669998515809847770780194403) (15630064375456190462562231485556642376092991977540877572619392394639000263961654958410996572158698589123860329419505613223930874164755192008264138171088896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (46890193126368571387686694456669927128278975932622632717858177183917000791884964875232989716476095767371580988258516839671792622494265576024792414513266688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (318815949043 : Int) * 46890193126368571387686694456669927128278975932622632717858177183917000791884964875232989716476095767371580988258516839671792622494265576024792414513266688000000000000000000000 ≤ (13596346818684792497341872338424503328879336891397526435632703084565088327618967444223898876757420352273221857896299116094725935806265721621989703913099008394526203229370285271 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26404015035725230437923147620537060128741348817327443800508684514560863310843840784183298516675560472567914075942476309356997114955917375289201519639614537009910249762687287296 rfl
  have hInt115 : (13596346818684792497341872338424503328879336891397526435632703084565088327618967444223898876757420352273221857896299116094725935806265721621989703913099008394526203229370285271 : Int) * 1099511627776 < ((318815949043 : Int)+1) * 46890193126368571387686694456669927128278975932622632717858177183917000791884964875232989716476095767371580988258516839671792622494265576024792414513266688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20486178090643340949763546836132866999537627115295188917349492669356137481041124091049691199800535294803666912316040530314795507538348200735590894873652150990089750237312712703 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G007082P08LogY * q11EdgeS001G007082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G007082P08LogY) * q11EdgeS001G007082P08LogP6) / ((1 : Rat) - (q11EdgeS001G007082P08LogY ^ 2))))) + ((q11EdgeS001G007082P08LogK : Rat) * L2.lo))) = N3.frac (318815949043) 1099511627776 := root129_rdn_cert (318815949043 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (15630064375456190462562231485556642376092991977540877572619392394639000263961654958410996572158698589123860329419505613223930874164755192008264138171088896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((318815952539 : Int)-1) * 15630064375456190462562231485556642376092991977540877572619392394639000263961654958410996572158698589123860329419505613223930874164755192008264138171088896000000000000000000000 < (4532115655904777226749750928849528234009164551227336369532333291012520210481732971776301503144636797363252871377479895993214722992996476692842873647669998515809847770780194403 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1630084027745034411317019257984282035717964146089174636905534023899897838438484816886846239217411587008733115189369585615049048684696794429783186882771745341296477544254537727 rfl
  have hInt119 : (4532115655904777226749750928849528234009164551227336369532333291012520210481732971776301503144636797363252871377479895993214722992996476692842873647669998515809847770780194403 : Int) * 1099511627776 ≤ (318815952539 : Int) * 15630064375456190462562231485556642376092991977540877572619392394639000263961654958410996572158698589123860329419505613223930874164755192008264138171088896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13999980347711156051245212227572360340375027831451702935713858370739102425523170141524150332941287002115127214230136027608881825480058397578480951288317150658703522455745462272 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G007082P08LogY * q11EdgeS001G007082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082P08LogY) * q11EdgeS001G007082P08LogP6) / ((1 : Rat) - (q11EdgeS001G007082P08LogY ^ 2))))) + ((q11EdgeS001G007082P08LogUp - q11EdgeS001G007082P08LogDown) / q11EdgeS001G007082P08LogDown)) + ((q11EdgeS001G007082P08LogK : Rat) * L2.hi))) = N3.frac (318815952539) 1099511627776 := root129_rup_cert (318815952539 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G007082P08LogPositive.lo = N3.frac (318815949043) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G007082P08LogPositive.hi = N3.frac (318815952539) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (318815949043 : Int) * 1099511627776 = (318815949043 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G007082P08LogY * q11EdgeS001G007082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G007082P08LogY) * q11EdgeS001G007082P08LogP6) / ((1 : Rat) - (q11EdgeS001G007082P08LogY ^ 2))))) + ((q11EdgeS001G007082P08LogK : Rat) * L2.lo))) = q11EdgeS001G007082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (318815952539 : Int) * 1099511627776 = (318815952539 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G007082P08LogY * q11EdgeS001G007082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082P08LogY) * q11EdgeS001G007082P08LogP6) / ((1 : Rat) - (q11EdgeS001G007082P08LogY ^ 2))))) + ((q11EdgeS001G007082P08LogUp - q11EdgeS001G007082P08LogDown) / q11EdgeS001G007082P08LogDown)) + ((q11EdgeS001G007082P08LogK : Rat) * L2.hi))) = q11EdgeS001G007082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G007082P08LogValue : QI := ⟨((318815949043 : Rat) / 1099511627776), ((318815952539 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G007082P08LogValue_exact : logI q11EdgeS001G007082P08LogArgument = q11EdgeS001G007082P08LogValue := by
  refine q11LogI082_exact q11EdgeS001G007082P08LogArgument q11EdgeS001G007082P08LogK q11EdgeS001G007082P08LogPositive q11EdgeS001G007082P08LogValue q11EdgeS001G007082P08LogK_exact q11EdgeS001G007082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P08LogArgument = N3.frac (33498223845927174910891206475366681643282081) (25066467579220602928519400240028702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25066467579220602928519400240028702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25066467579220602928519400240028702024999999 rfl
  have hInt7 : (0 : Int) * 25066467579220602928519400240028702025000000 < (33498223845927174910891206475366681643282081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33498223845927174910891206475366681643282080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G007082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G007082P08LogPositive.lo = N3.frac (318815949043) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G007082P08LogPositive.hi = N3.frac (318815952539) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G007082P08LogValue.lo = N3.frac (318815949043) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G007082P08LogValue.hi = N3.frac (318815952539) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (318815949043 : Int) * 1099511627776 = (318815949043 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G007082P08LogPositive.lo = q11EdgeS001G007082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (318815952539 : Int) * 1099511627776 = (318815952539 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G007082P08LogPositive.hi = q11EdgeS001G007082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G007082P08AtanMagnitude : Rat := ((5772699387346114067759 : Rat) / 417331557950000000000)
def q11EdgeS001G007082P08AtanReduced : Rat := ((417331557950000000000 : Rat) / 5772699387346114067759)
def q11EdgeS001G007082P08AtanRatio : Rat := ((417331557950000000000 : Rat) / 5772699387346114067759)
def q11EdgeS001G007082P08AtanDown : Rat := ((79488099035 : Rat) / 1099511627776)
def q11EdgeS001G007082P08AtanUp : Rat := ((19872024759 : Rat) / 274877906944)
def q11EdgeS001G007082P08AtanIndex : Nat := 0
theorem q11EdgeS001G007082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G007082P08AtanArgument = q11EdgeS001G007082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS001G007082P08AtanArgument = N3.frac (5772699387346114067759) (417331557950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (417331557950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417331557949999999999 rfl
  have hInt5 : (0 : Int) * 417331557950000000000 ≤ (5772699387346114067759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5772699387346114067759 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G007082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G007082P08AtanMagnitude = N3.frac (5772699387346114067759) (417331557950000000000) := rfl
  have hInt8 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5772699387346114067759 : Int) * 417331557950000000000 = (5772699387346114067759 : Int) * 417331557950000000000 := rfl
  have hBridge11 : q11EdgeS001G007082P08AtanArgument = q11EdgeS001G007082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G007082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS001G007082P08AtanMagnitude = q11EdgeS001G007082P08AtanReduced := by
  have hBridge1 : q11EdgeS001G007082P08AtanMagnitude = N3.frac (5772699387346114067759) (417331557950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (417331557950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417331557949999999999 rfl
  have hInt5 : (1 : Int) * 417331557950000000000 < (5772699387346114067759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5355367829396114067758 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G007082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5772699387346114067759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5772699387346114067759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 417331557950000000000 * (5772699387346114067759 : Int) = (417331557950000000000 : Int) * 1 * (5772699387346114067759 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G007082P08AtanMagnitude) = N3.frac (417331557950000000000) (5772699387346114067759) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G007082P08AtanReduced = N3.frac (417331557950000000000) (5772699387346114067759) := rfl
  have hInt14 : (5772699387346114067759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5772699387346114067759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (417331557950000000000 : Int) * 5772699387346114067759 = (417331557950000000000 : Int) * 5772699387346114067759 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G007082P08AtanMagnitude) = q11EdgeS001G007082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G007082P08AtanIndex_exact : atIdx q11EdgeS001G007082P08AtanReduced = q11EdgeS001G007082P08AtanIndex := by
  have hBridge1 : q11EdgeS001G007082P08AtanReduced = N3.frac (417331557950000000000) (5772699387346114067759) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5772699387346114067759 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5772699387346114067758 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (417331557950000000000 : Int) * 8 < (1 : Int) * 5772699387346114067759 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2434046923746114067758 rfl
  have hBridge13 : q11EdgeS001G007082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G007082P08AtanIndex]
theorem q11EdgeS001G007082P08AtanRatio_exact : (q11EdgeS001G007082P08AtanReduced - (q11EdgeS001G007082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS001G007082P08AtanReduced * ((q11EdgeS001G007082P08AtanIndex : Rat) / 4)) = q11EdgeS001G007082P08AtanRatio := by
  have hBridge1 : q11EdgeS001G007082P08AtanReduced = N3.frac (417331557950000000000) (5772699387346114067759) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G007082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G007082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G007082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G007082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5772699387346114067759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5772699387346114067759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((417331557950000000000 : Int) * 1 - (0 : Int) * 5772699387346114067759) * (5772699387346114067759 : Int) = (417331557950000000000 : Int) * 5772699387346114067759 * 1 := rfl
  have hBridge16 : (q11EdgeS001G007082P08AtanReduced - ((q11EdgeS001G007082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (417331557950000000000) (5772699387346114067759) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5772699387346114067759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (417331557950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5772699387346114067759 * 1 := rfl
  have hBridge22 : (q11EdgeS001G007082P08AtanReduced * ((q11EdgeS001G007082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G007082P08AtanReduced * ((q11EdgeS001G007082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5772699387346114067759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5772699387346114067759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (417331557950000000000 : Int) * 1 * (5772699387346114067759 : Int) = (417331557950000000000 : Int) * 5772699387346114067759 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G007082P08AtanReduced - ((q11EdgeS001G007082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G007082P08AtanReduced * ((q11EdgeS001G007082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (417331557950000000000) (5772699387346114067759) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G007082P08AtanRatio = N3.frac (417331557950000000000) (5772699387346114067759) := rfl
  have hInt35 : (5772699387346114067759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5772699387346114067759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (417331557950000000000 : Int) * 5772699387346114067759 = (417331557950000000000 : Int) * 5772699387346114067759 := rfl
  have hBridge38 : ((q11EdgeS001G007082P08AtanReduced - ((q11EdgeS001G007082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G007082P08AtanReduced * ((q11EdgeS001G007082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G007082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G007082P08AtanDown_exact : rdn q11EdgeS001G007082P08AtanRatio = q11EdgeS001G007082P08AtanDown := by
  have hBridge1 : q11EdgeS001G007082P08AtanRatio = N3.frac (417331557950000000000) (5772699387346114067759) := rfl
  have hInt2 : 0 < (5772699387346114067759 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (79488099035 : Int) * 5772699387346114067759 ≤ (417331557950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3246832778765907487435 rfl
  have hInt4 : (417331557950000000000 : Int) * 1099511627776 < ((79488099035 : Int)+1) * 5772699387346114067759 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2525866608580206580323 rfl
  have hBridge5 : (rdn q11EdgeS001G007082P08AtanRatio) = N3.frac (79488099035) 1099511627776 := root129_rdn_cert (79488099035 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G007082P08AtanDown = N3.frac (79488099035) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79488099035 : Int) * 1099511627776 = (79488099035 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G007082P08AtanRatio) = q11EdgeS001G007082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G007082P08AtanUp_exact : rup q11EdgeS001G007082P08AtanRatio = q11EdgeS001G007082P08AtanUp := by
  have hBridge1 : q11EdgeS001G007082P08AtanRatio = N3.frac (417331557950000000000) (5772699387346114067759) := rfl
  have hInt2 : 0 < (5772699387346114067759 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((79488099036 : Int)-1) * 5772699387346114067759 < (417331557950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3246832778765907487434 rfl
  have hInt4 : (417331557950000000000 : Int) * 1099511627776 ≤ (79488099036 : Int) * 5772699387346114067759 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2525866608580206580324 rfl
  have hBridge5 : (rup q11EdgeS001G007082P08AtanRatio) = N3.frac (79488099036) 1099511627776 := root129_rup_cert (79488099036 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G007082P08AtanUp = N3.frac (19872024759) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79488099036 : Int) * 274877906944 = (19872024759 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G007082P08AtanRatio) = q11EdgeS001G007082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G007082P08AtanH0 : Rat := ((1786391345424134444658979276072363938632865337364711491084268646928473825314813025765481700162194710008283384862957463097593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS001G007082P08AtanH1 : Rat := ((491871487035941891846130306155775512298638298531456554781573769640018008098714878435749947324882271 : Rat) / (693 * 2 ^ 320))
def q11EdgeS001G007082P08AtanH2 : Rat := ((1219872543677631939130906761111028748515347635334216006257890274853260510893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G007082P08AtanH3 : Rat := ((144103018358359962156673367498034748032319904382799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G007082P08AtanH4 : Rat := ((13241318794767139210386911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G007082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G007082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G007082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G007082P08AtanP1 : Rat := ((6318357888197967931225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G007082P08AtanP2 : Rat := ((39921646403353485023692231807393506330000625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G007082P08AtanP3 : Rat := ((252239249462478527501303531057103628682150215121329165884207015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G007082P08AtanP4 : Rat := ((1593737851554386246658319663087321019251449199223392863481198139141509310782912500390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G007082P08AtanP5 : Rat := ((10069806126088338387959505679918817307911729842053075569152773363944478549300822948236677322782524035634765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G007082P08AtanP6 : Rat := ((63624638969394474124995686789557957325602168343657053118758858438228654804853023984049098942566103120361642317668452730468994140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G007082P08AtanH6_exact : hsum (-q11EdgeS001G007082P08AtanDown ^ 2) 6 0 = q11EdgeS001G007082P08AtanH6 := by
  have hBridge1 : q11EdgeS001G007082P08AtanDown = N3.frac (79488099035) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79488099035 : Int) * (79488099035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6318357888197967931225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082P08AtanDown * q11EdgeS001G007082P08AtanDown) = N3.frac (6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P08AtanDown ^ 2) = (q11EdgeS001G007082P08AtanDown * q11EdgeS001G007082P08AtanDown) := pow_two q11EdgeS001G007082P08AtanDown
  have hBridge8 : (q11EdgeS001G007082P08AtanDown ^ 2) = N3.frac (6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P08AtanDown ^ 2)) = N3.frac (-6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G007082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G007082P08AtanH5_exact : hsum (-q11EdgeS001G007082P08AtanDown ^ 2) 5 1 = q11EdgeS001G007082P08AtanH5 := by
  have hBridge1 : q11EdgeS001G007082P08AtanDown = N3.frac (79488099035) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79488099035 : Int) * (79488099035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6318357888197967931225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082P08AtanDown * q11EdgeS001G007082P08AtanDown) = N3.frac (6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P08AtanDown ^ 2) = (q11EdgeS001G007082P08AtanDown * q11EdgeS001G007082P08AtanDown) := pow_two q11EdgeS001G007082P08AtanDown
  have hBridge8 : (q11EdgeS001G007082P08AtanDown ^ 2) = N3.frac (6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P08AtanDown ^ 2)) = N3.frac (-6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6318357888197967931225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P08AtanDown ^ 2)) * q11EdgeS001G007082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G007082P08AtanDown ^ 2)) * q11EdgeS001G007082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G007082P08AtanDown ^ 2)) * q11EdgeS001G007082P08AtanH6)) = q11EdgeS001G007082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P08AtanDown ^ 2) 5 0 q11EdgeS001G007082P08AtanH6 q11EdgeS001G007082P08AtanH5 q11EdgeS001G007082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c5b51223c14febaf : q11EdgeS001G007082P08AtanH4 = N3.frac (13241318794767139210386911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G007082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P08AtanH4_exact : hsum (-q11EdgeS001G007082P08AtanDown ^ 2) 4 2 = q11EdgeS001G007082P08AtanH4 := by
  have hBridge1 : q11EdgeS001G007082P08AtanDown = N3.frac (79488099035) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79488099035 : Int) * (79488099035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6318357888197967931225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082P08AtanDown * q11EdgeS001G007082P08AtanDown) = N3.frac (6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P08AtanDown ^ 2) = (q11EdgeS001G007082P08AtanDown * q11EdgeS001G007082P08AtanDown) := pow_two q11EdgeS001G007082P08AtanDown
  have hBridge8 : (q11EdgeS001G007082P08AtanDown ^ 2) = N3.frac (6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P08AtanDown ^ 2)) = N3.frac (-6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P08AtanH4 = N3.frac (13241318794767139210386911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c5b51223c14febaf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6318357888197967931225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6318357888197967931225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P08AtanDown ^ 2)) * q11EdgeS001G007082P08AtanH5) = N3.frac (-6318357888197967931225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6318357888197967931225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13241318794767139210386911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G007082P08AtanDown ^ 2)) * q11EdgeS001G007082P08AtanH5)) = N3.frac (13241318794767139210386911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13241318794767139210386911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13241318794767139210386911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G007082P08AtanDown ^ 2)) * q11EdgeS001G007082P08AtanH5)) = q11EdgeS001G007082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P08AtanDown ^ 2) 4 1 q11EdgeS001G007082P08AtanH5 q11EdgeS001G007082P08AtanH4 q11EdgeS001G007082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b9e0fa80487eff1b : q11EdgeS001G007082P08AtanH3 = N3.frac (144103018358359962156673367498034748032319904382799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G007082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P08AtanH3_exact : hsum (-q11EdgeS001G007082P08AtanDown ^ 2) 3 3 = q11EdgeS001G007082P08AtanH3 := by
  have hBridge1 : q11EdgeS001G007082P08AtanDown = N3.frac (79488099035) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79488099035 : Int) * (79488099035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6318357888197967931225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082P08AtanDown * q11EdgeS001G007082P08AtanDown) = N3.frac (6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P08AtanDown ^ 2) = (q11EdgeS001G007082P08AtanDown * q11EdgeS001G007082P08AtanDown) := pow_two q11EdgeS001G007082P08AtanDown
  have hBridge8 : (q11EdgeS001G007082P08AtanDown ^ 2) = N3.frac (6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P08AtanDown ^ 2)) = N3.frac (-6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P08AtanH3 = N3.frac (144103018358359962156673367498034748032319904382799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b9e0fa80487eff1b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P08AtanH4 = N3.frac (13241318794767139210386911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c5b51223c14febaf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6318357888197967931225 : Int) * (13241318794767139210386911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-83663391057060963641632991553895844802488195975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P08AtanDown ^ 2)) * q11EdgeS001G007082P08AtanH4) = N3.frac (-83663391057060963641632991553895844802488195975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-83663391057060963641632991553895844802488195975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144103018358359962156673367498034748032319904382799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G007082P08AtanDown ^ 2)) * q11EdgeS001G007082P08AtanH4)) = N3.frac (144103018358359962156673367498034748032319904382799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144103018358359962156673367498034748032319904382799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144103018358359962156673367498034748032319904382799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G007082P08AtanDown ^ 2)) * q11EdgeS001G007082P08AtanH4)) = q11EdgeS001G007082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P08AtanDown ^ 2) 3 2 q11EdgeS001G007082P08AtanH4 q11EdgeS001G007082P08AtanH3 q11EdgeS001G007082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c44e19a579673dde : q11EdgeS001G007082P08AtanH2 = N3.frac (1219872543677631939130906761111028748515347635334216006257890274853260510893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G007082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P08AtanH2_exact : hsum (-q11EdgeS001G007082P08AtanDown ^ 2) 2 4 = q11EdgeS001G007082P08AtanH2 := by
  have hBridge1 : q11EdgeS001G007082P08AtanDown = N3.frac (79488099035) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79488099035 : Int) * (79488099035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6318357888197967931225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082P08AtanDown * q11EdgeS001G007082P08AtanDown) = N3.frac (6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P08AtanDown ^ 2) = (q11EdgeS001G007082P08AtanDown * q11EdgeS001G007082P08AtanDown) := pow_two q11EdgeS001G007082P08AtanDown
  have hBridge8 : (q11EdgeS001G007082P08AtanDown ^ 2) = N3.frac (6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P08AtanDown ^ 2)) = N3.frac (-6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P08AtanH2 = N3.frac (1219872543677631939130906761111028748515347635334216006257890274853260510893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c44e19a579673dde
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P08AtanH3 = N3.frac (144103018358359962156673367498034748032319904382799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b9e0fa80487eff1b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6318357888197967931225 : Int) * (144103018358359962156673367498034748032319904382799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-910494442757680254063681380762756590619741040117586344076564528504998775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P08AtanDown ^ 2)) * q11EdgeS001G007082P08AtanH3) = N3.frac (-910494442757680254063681380762756590619741040117586344076564528504998775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-910494442757680254063681380762756590619741040117586344076564528504998775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219872543677631939130906761111028748515347635334216006257890274853260510893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G007082P08AtanDown ^ 2)) * q11EdgeS001G007082P08AtanH3)) = N3.frac (1219872543677631939130906761111028748515347635334216006257890274853260510893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219872543677631939130906761111028748515347635334216006257890274853260510893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219872543677631939130906761111028748515347635334216006257890274853260510893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G007082P08AtanDown ^ 2)) * q11EdgeS001G007082P08AtanH3)) = q11EdgeS001G007082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P08AtanDown ^ 2) 2 3 q11EdgeS001G007082P08AtanH3 q11EdgeS001G007082P08AtanH2 q11EdgeS001G007082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_58970e16efbc984f : q11EdgeS001G007082P08AtanH1 = N3.frac (491871487035941891846130306155775512298638298531456554781573769640018008098714878435749947324882271) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G007082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P08AtanH1_exact : hsum (-q11EdgeS001G007082P08AtanDown ^ 2) 1 5 = q11EdgeS001G007082P08AtanH1 := by
  have hBridge1 : q11EdgeS001G007082P08AtanDown = N3.frac (79488099035) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79488099035 : Int) * (79488099035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6318357888197967931225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082P08AtanDown * q11EdgeS001G007082P08AtanDown) = N3.frac (6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P08AtanDown ^ 2) = (q11EdgeS001G007082P08AtanDown * q11EdgeS001G007082P08AtanDown) := pow_two q11EdgeS001G007082P08AtanDown
  have hBridge8 : (q11EdgeS001G007082P08AtanDown ^ 2) = N3.frac (6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P08AtanDown ^ 2)) = N3.frac (-6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P08AtanH1 = N3.frac (491871487035941891846130306155775512298638298531456554781573769640018008098714878435749947324882271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_58970e16efbc984f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P08AtanH2 = N3.frac (1219872543677631939130906761111028748515347635334216006257890274853260510893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c44e19a579673dde
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6318357888197967931225 : Int) * (1219872543677631939130906761111028748515347635334216006257890274853260510893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1541518261788337187119707969391026174586446132930235076192841766914748556613088619554294757466785 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P08AtanDown ^ 2)) * q11EdgeS001G007082P08AtanH2) = N3.frac (-1541518261788337187119707969391026174586446132930235076192841766914748556613088619554294757466785) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1541518261788337187119707969391026174586446132930235076192841766914748556613088619554294757466785 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (491871487035941891846130306155775512298638298531456554781573769640018008098714878435749947324882271 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G007082P08AtanDown ^ 2)) * q11EdgeS001G007082P08AtanH2)) = N3.frac (491871487035941891846130306155775512298638298531456554781573769640018008098714878435749947324882271) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (491871487035941891846130306155775512298638298531456554781573769640018008098714878435749947324882271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (491871487035941891846130306155775512298638298531456554781573769640018008098714878435749947324882271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G007082P08AtanDown ^ 2)) * q11EdgeS001G007082P08AtanH2)) = q11EdgeS001G007082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P08AtanDown ^ 2) 1 4 q11EdgeS001G007082P08AtanH2 q11EdgeS001G007082P08AtanH1 q11EdgeS001G007082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1f9cdebf6dfcf051 : q11EdgeS001G007082P08AtanH0 = N3.frac (1786391345424134444658979276072363938632865337364711491084268646928473825314813025765481700162194710008283384862957463097593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G007082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P08AtanH0_exact : hsum (-q11EdgeS001G007082P08AtanDown ^ 2) 0 6 = q11EdgeS001G007082P08AtanH0 := by
  have hBridge1 : q11EdgeS001G007082P08AtanDown = N3.frac (79488099035) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79488099035 : Int) * (79488099035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6318357888197967931225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082P08AtanDown * q11EdgeS001G007082P08AtanDown) = N3.frac (6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P08AtanDown ^ 2) = (q11EdgeS001G007082P08AtanDown * q11EdgeS001G007082P08AtanDown) := pow_two q11EdgeS001G007082P08AtanDown
  have hBridge8 : (q11EdgeS001G007082P08AtanDown ^ 2) = N3.frac (6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P08AtanDown ^ 2)) = N3.frac (-6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P08AtanH0 = N3.frac (1786391345424134444658979276072363938632865337364711491084268646928473825314813025765481700162194710008283384862957463097593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1f9cdebf6dfcf051
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P08AtanH1 = N3.frac (491871487035941891846130306155775512298638298531456554781573769640018008098714878435749947324882271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_58970e16efbc984f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6318357888197967931225 : Int) * (491871487035941891846130306155775512298638298531456554781573769640018008098714878435749947324882271 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-3107820090093207972572710125723290277620777065940403307378287154194976742857922112862529660940807176797513314156549811975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P08AtanDown ^ 2)) * q11EdgeS001G007082P08AtanH1) = N3.frac (-3107820090093207972572710125723290277620777065940403307378287154194976742857922112862529660940807176797513314156549811975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-3107820090093207972572710125723290277620777065940403307378287154194976742857922112862529660940807176797513314156549811975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1786391345424134444658979276072363938632865337364711491084268646928473825314813025765481700162194710008283384862957463097593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G007082P08AtanDown ^ 2)) * q11EdgeS001G007082P08AtanH1)) = N3.frac (1786391345424134444658979276072363938632865337364711491084268646928473825314813025765481700162194710008283384862957463097593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1786391345424134444658979276072363938632865337364711491084268646928473825314813025765481700162194710008283384862957463097593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1786391345424134444658979276072363938632865337364711491084268646928473825314813025765481700162194710008283384862957463097593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G007082P08AtanDown ^ 2)) * q11EdgeS001G007082P08AtanH1)) = q11EdgeS001G007082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P08AtanDown ^ 2) 0 5 q11EdgeS001G007082P08AtanH1 q11EdgeS001G007082P08AtanH0 q11EdgeS001G007082P08AtanH1_exact hBridge33
theorem q11EdgeS001G007082P08AtanP0_exact : (q11EdgeS001G007082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G007082P08AtanP0 := by
  have hBridge1 : q11EdgeS001G007082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G007082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d72c6b7945dd78d8 : q11EdgeS001G007082P08AtanP1 = N3.frac (6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G007082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P08AtanP1_exact : (q11EdgeS001G007082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G007082P08AtanP1 := by
  have hBridge1 : q11EdgeS001G007082P08AtanP1 = N3.frac (6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d72c6b7945dd78d8
  have hBridge2 : q11EdgeS001G007082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G007082P08AtanDown = N3.frac (79488099035) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (79488099035 : Int) * (79488099035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6318357888197967931225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G007082P08AtanDown * q11EdgeS001G007082P08AtanDown) = N3.frac (6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P08AtanDown ^ 2) = (q11EdgeS001G007082P08AtanDown * q11EdgeS001G007082P08AtanDown) := pow_two q11EdgeS001G007082P08AtanDown
  have hBridge10 : (q11EdgeS001G007082P08AtanDown ^ 2) = N3.frac (6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6318357888197967931225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6318357888197967931225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P08AtanP0 * (q11EdgeS001G007082P08AtanDown ^ 2)) = N3.frac (6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6318357888197967931225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6318357888197967931225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P08AtanP0 * (q11EdgeS001G007082P08AtanDown ^ 2)) = q11EdgeS001G007082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P08AtanDown ^ 2) 0 q11EdgeS001G007082P08AtanP0 q11EdgeS001G007082P08AtanP1 q11EdgeS001G007082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_de46d713803a7e9c : q11EdgeS001G007082P08AtanP2 = N3.frac (39921646403353485023692231807393506330000625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G007082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P08AtanP2_exact : (q11EdgeS001G007082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G007082P08AtanP2 := by
  have hBridge1 : q11EdgeS001G007082P08AtanP2 = N3.frac (39921646403353485023692231807393506330000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_de46d713803a7e9c
  have hBridge2 : q11EdgeS001G007082P08AtanP1 = N3.frac (6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d72c6b7945dd78d8
  have hBridge3 : q11EdgeS001G007082P08AtanDown = N3.frac (79488099035) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (79488099035 : Int) * (79488099035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6318357888197967931225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G007082P08AtanDown * q11EdgeS001G007082P08AtanDown) = N3.frac (6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P08AtanDown ^ 2) = (q11EdgeS001G007082P08AtanDown * q11EdgeS001G007082P08AtanDown) := pow_two q11EdgeS001G007082P08AtanDown
  have hBridge10 : (q11EdgeS001G007082P08AtanDown ^ 2) = N3.frac (6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6318357888197967931225 : Int) * (6318357888197967931225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (39921646403353485023692231807393506330000625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P08AtanP1 * (q11EdgeS001G007082P08AtanDown ^ 2)) = N3.frac (39921646403353485023692231807393506330000625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39921646403353485023692231807393506330000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (39921646403353485023692231807393506330000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P08AtanP1 * (q11EdgeS001G007082P08AtanDown ^ 2)) = q11EdgeS001G007082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P08AtanDown ^ 2) 1 q11EdgeS001G007082P08AtanP1 q11EdgeS001G007082P08AtanP2 q11EdgeS001G007082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_767fd708a2b5d6fd : q11EdgeS001G007082P08AtanP3 = N3.frac (252239249462478527501303531057103628682150215121329165884207015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G007082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P08AtanP3_exact : (q11EdgeS001G007082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G007082P08AtanP3 := by
  have hBridge1 : q11EdgeS001G007082P08AtanP3 = N3.frac (252239249462478527501303531057103628682150215121329165884207015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_767fd708a2b5d6fd
  have hBridge2 : q11EdgeS001G007082P08AtanP2 = N3.frac (39921646403353485023692231807393506330000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_de46d713803a7e9c
  have hBridge3 : q11EdgeS001G007082P08AtanDown = N3.frac (79488099035) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (79488099035 : Int) * (79488099035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6318357888197967931225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G007082P08AtanDown * q11EdgeS001G007082P08AtanDown) = N3.frac (6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P08AtanDown ^ 2) = (q11EdgeS001G007082P08AtanDown * q11EdgeS001G007082P08AtanDown) := pow_two q11EdgeS001G007082P08AtanDown
  have hBridge10 : (q11EdgeS001G007082P08AtanDown ^ 2) = N3.frac (6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39921646403353485023692231807393506330000625 : Int) * (6318357888197967931225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (252239249462478527501303531057103628682150215121329165884207015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P08AtanP2 * (q11EdgeS001G007082P08AtanDown ^ 2)) = N3.frac (252239249462478527501303531057103628682150215121329165884207015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (252239249462478527501303531057103628682150215121329165884207015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (252239249462478527501303531057103628682150215121329165884207015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P08AtanP2 * (q11EdgeS001G007082P08AtanDown ^ 2)) = q11EdgeS001G007082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P08AtanDown ^ 2) 2 q11EdgeS001G007082P08AtanP2 q11EdgeS001G007082P08AtanP3 q11EdgeS001G007082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_28aeb1613ceb7232 : q11EdgeS001G007082P08AtanP4 = N3.frac (1593737851554386246658319663087321019251449199223392863481198139141509310782912500390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G007082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P08AtanP4_exact : (q11EdgeS001G007082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G007082P08AtanP4 := by
  have hBridge1 : q11EdgeS001G007082P08AtanP4 = N3.frac (1593737851554386246658319663087321019251449199223392863481198139141509310782912500390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_28aeb1613ceb7232
  have hBridge2 : q11EdgeS001G007082P08AtanP3 = N3.frac (252239249462478527501303531057103628682150215121329165884207015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_767fd708a2b5d6fd
  have hBridge3 : q11EdgeS001G007082P08AtanDown = N3.frac (79488099035) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (79488099035 : Int) * (79488099035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6318357888197967931225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G007082P08AtanDown * q11EdgeS001G007082P08AtanDown) = N3.frac (6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P08AtanDown ^ 2) = (q11EdgeS001G007082P08AtanDown * q11EdgeS001G007082P08AtanDown) := pow_two q11EdgeS001G007082P08AtanDown
  have hBridge10 : (q11EdgeS001G007082P08AtanDown ^ 2) = N3.frac (6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (252239249462478527501303531057103628682150215121329165884207015625 : Int) * (6318357888197967931225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1593737851554386246658319663087321019251449199223392863481198139141509310782912500390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P08AtanP3 * (q11EdgeS001G007082P08AtanDown ^ 2)) = N3.frac (1593737851554386246658319663087321019251449199223392863481198139141509310782912500390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1593737851554386246658319663087321019251449199223392863481198139141509310782912500390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1593737851554386246658319663087321019251449199223392863481198139141509310782912500390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P08AtanP3 * (q11EdgeS001G007082P08AtanDown ^ 2)) = q11EdgeS001G007082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P08AtanDown ^ 2) 3 q11EdgeS001G007082P08AtanP3 q11EdgeS001G007082P08AtanP4 q11EdgeS001G007082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0f6c4eb1b44f13d2 : q11EdgeS001G007082P08AtanP5 = N3.frac (10069806126088338387959505679918817307911729842053075569152773363944478549300822948236677322782524035634765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G007082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P08AtanP5_exact : (q11EdgeS001G007082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G007082P08AtanP5 := by
  have hBridge1 : q11EdgeS001G007082P08AtanP5 = N3.frac (10069806126088338387959505679918817307911729842053075569152773363944478549300822948236677322782524035634765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0f6c4eb1b44f13d2
  have hBridge2 : q11EdgeS001G007082P08AtanP4 = N3.frac (1593737851554386246658319663087321019251449199223392863481198139141509310782912500390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_28aeb1613ceb7232
  have hBridge3 : q11EdgeS001G007082P08AtanDown = N3.frac (79488099035) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (79488099035 : Int) * (79488099035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6318357888197967931225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G007082P08AtanDown * q11EdgeS001G007082P08AtanDown) = N3.frac (6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P08AtanDown ^ 2) = (q11EdgeS001G007082P08AtanDown * q11EdgeS001G007082P08AtanDown) := pow_two q11EdgeS001G007082P08AtanDown
  have hBridge10 : (q11EdgeS001G007082P08AtanDown ^ 2) = N3.frac (6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1593737851554386246658319663087321019251449199223392863481198139141509310782912500390625 : Int) * (6318357888197967931225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (10069806126088338387959505679918817307911729842053075569152773363944478549300822948236677322782524035634765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P08AtanP4 * (q11EdgeS001G007082P08AtanDown ^ 2)) = N3.frac (10069806126088338387959505679918817307911729842053075569152773363944478549300822948236677322782524035634765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10069806126088338387959505679918817307911729842053075569152773363944478549300822948236677322782524035634765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (10069806126088338387959505679918817307911729842053075569152773363944478549300822948236677322782524035634765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P08AtanP4 * (q11EdgeS001G007082P08AtanDown ^ 2)) = q11EdgeS001G007082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P08AtanDown ^ 2) 4 q11EdgeS001G007082P08AtanP4 q11EdgeS001G007082P08AtanP5 q11EdgeS001G007082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_30d2943f9ed836a9 : q11EdgeS001G007082P08AtanP6 = N3.frac (63624638969394474124995686789557957325602168343657053118758858438228654804853023984049098942566103120361642317668452730468994140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G007082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P08AtanP6_exact : (q11EdgeS001G007082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G007082P08AtanP6 := by
  have hBridge1 : q11EdgeS001G007082P08AtanP6 = N3.frac (63624638969394474124995686789557957325602168343657053118758858438228654804853023984049098942566103120361642317668452730468994140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_30d2943f9ed836a9
  have hBridge2 : q11EdgeS001G007082P08AtanP5 = N3.frac (10069806126088338387959505679918817307911729842053075569152773363944478549300822948236677322782524035634765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0f6c4eb1b44f13d2
  have hBridge3 : q11EdgeS001G007082P08AtanDown = N3.frac (79488099035) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (79488099035 : Int) * (79488099035 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6318357888197967931225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G007082P08AtanDown * q11EdgeS001G007082P08AtanDown) = N3.frac (6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P08AtanDown ^ 2) = (q11EdgeS001G007082P08AtanDown * q11EdgeS001G007082P08AtanDown) := pow_two q11EdgeS001G007082P08AtanDown
  have hBridge10 : (q11EdgeS001G007082P08AtanDown ^ 2) = N3.frac (6318357888197967931225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10069806126088338387959505679918817307911729842053075569152773363944478549300822948236677322782524035634765625 : Int) * (6318357888197967931225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (63624638969394474124995686789557957325602168343657053118758858438228654804853023984049098942566103120361642317668452730468994140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P08AtanP5 * (q11EdgeS001G007082P08AtanDown ^ 2)) = N3.frac (63624638969394474124995686789557957325602168343657053118758858438228654804853023984049098942566103120361642317668452730468994140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63624638969394474124995686789557957325602168343657053118758858438228654804853023984049098942566103120361642317668452730468994140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (63624638969394474124995686789557957325602168343657053118758858438228654804853023984049098942566103120361642317668452730468994140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P08AtanP5 * (q11EdgeS001G007082P08AtanDown ^ 2)) = q11EdgeS001G007082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P08AtanDown ^ 2) 5 q11EdgeS001G007082P08AtanP5 q11EdgeS001G007082P08AtanP6 q11EdgeS001G007082P08AtanP5_exact hBridge19
def q11EdgeS001G007082P08AtanSeries : QI := ⟨((2231627591762597657781964071046057044618537212917292466594173267935364588644724679623650535148088490514773875938911566135805395553868601639954030502808148019065 : Rat) / (9009 * 2 ^ 520)), ((2231627591790728500030383248031308270013082828212406044161135052569755532595411222168811744358028249965774225309630512303925040858118387996346328778049996683399 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS001G007082P08AtanShifted : QI := ⟨((2231627591762597657781964071046057044618537212917292466594173267935364588644724679623650535148088490514773875938911566135805395553868601639954030502808148019065 : Rat) / (9009 * 2 ^ 520)), ((2231627591790728500030383248031308270013082828212406044161135052569755532595411222168811744358028249965774225309630512303925040858118387996346328778049996683399 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS001G007082P08AtanPositive : QI := ⟨((4419450003884664493337277207930933745835627656592422637993463843286168754342779561805976050956028548143311791771451864275424573784035653624615875323719624582004421843157718057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4419450003887347259527141517459813186400758412593172631918836218887161771542655712490777877963132798849501014000218930886008432414937411244619897755089927428398264402227030999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G007082P08AtanValue : QI := ⟨((823879386993 : Rat) / 549755813888), ((411939693497 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_40e3cd09fbe92bf3 : q11EdgeS001G007082P08AtanSeries.lo = N3.frac (2231627591762597657781964071046057044618537212917292466594173267935364588644724679623650535148088490514773875938911566135805395553868601639954030502808148019065) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G007082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2dd8692470fe2329 : q11EdgeS001G007082P08AtanSeries.hi = N3.frac (2231627591790728500030383248031308270013082828212406044161135052569755532595411222168811744358028249965774225309630512303925040858118387996346328778049996683399) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G007082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P08AtanSeries_exact : atser q11EdgeS001G007082P08AtanRatio = q11EdgeS001G007082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G007082P08AtanRatio q11EdgeS001G007082P08AtanDown q11EdgeS001G007082P08AtanUp q11EdgeS001G007082P08AtanH0 q11EdgeS001G007082P08AtanP6 q11EdgeS001G007082P08AtanSeries
    q11EdgeS001G007082P08AtanDown_exact q11EdgeS001G007082P08AtanUp_exact q11EdgeS001G007082P08AtanH0_exact q11EdgeS001G007082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P08AtanDown = N3.frac (79488099035) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G007082P08AtanUp = N3.frac (19872024759) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G007082P08AtanH0 = N3.frac (1786391345424134444658979276072363938632865337364711491084268646928473825314813025765481700162194710008283384862957463097593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1f9cdebf6dfcf051
  have hBridge7 : q11EdgeS001G007082P08AtanP6 = N3.frac (63624638969394474124995686789557957325602168343657053118758858438228654804853023984049098942566103120361642317668452730468994140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_30d2943f9ed836a9
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (79488099035 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79488099035 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G007082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (79488099035 : Int) * (1786391345424134444658979276072363938632865337364711491084268646928473825314813025765481700162194710008283384862957463097593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (141996852180340492816207671498452670580611862442264872917508865737595975988029147844554616066972708672091535366331782729693830254122755 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G007082P08AtanDown * q11EdgeS001G007082P08AtanH0) = N3.frac (141996852180340492816207671498452670580611862442264872917508865737595975988029147844554616066972708672091535366331782729693830254122755) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (79488099035 : Int) * (63624638969394474124995686789557957325602168343657053118758858438228654804853023984049098942566103120361642317668452730468994140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5057401603465348293229402120476224115769768898311353752380159755821464743102985769063325037049208181865328749562076900934735568246834716796875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G007082P08AtanDown * q11EdgeS001G007082P08AtanP6) = N3.frac (5057401603465348293229402120476224115769768898311353752380159755821464743102985769063325037049208181865328749562076900934735568246834716796875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5057401603465348293229402120476224115769768898311353752380159755821464743102985769063325037049208181865328749562076900934735568246834716796875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5057401603465348293229402120476224115769768898311353752380159755821464743102985769063325037049208181865328749562076900934735568246834716796875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G007082P08AtanDown * q11EdgeS001G007082P08AtanP6) / (13 : Rat)) = N3.frac (5057401603465348293229402120476224115769768898311353752380159755821464743102985769063325037049208181865328749562076900934735568246834716796875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((141996852180340492816207671498452670580611862442264872917508865737595975988029147844554616066972708672091535366331782729693830254122755 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5057401603465348293229402120476224115769768898311353752380159755821464743102985769063325037049208181865328749562076900934735568246834716796875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2231627591762597657781964071046057044618537212917292466594173267935364588644724679623650535148088490514773875938911566135805395553868601639954030502808148019065 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G007082P08AtanDown * q11EdgeS001G007082P08AtanH0) - ((q11EdgeS001G007082P08AtanDown * q11EdgeS001G007082P08AtanP6) / (13 : Rat))) = N3.frac (2231627591762597657781964071046057044618537212917292466594173267935364588644724679623650535148088490514773875938911566135805395553868601639954030502808148019065) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((141996852180340492816207671498452670580611862442264872917508865737595975988029147844554616066972708672091535366331782729693830254122755 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5057401603465348293229402120476224115769768898311353752380159755821464743102985769063325037049208181865328749562076900934735568246834716796875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2231627591762604667340586474018791460569876192963916923493866327471665387546146248173784475886364412283275226141451631481452288592453297183451620615725628487815 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G007082P08AtanDown * q11EdgeS001G007082P08AtanH0) + ((q11EdgeS001G007082P08AtanDown * q11EdgeS001G007082P08AtanP6) / (13 : Rat))) = N3.frac (2231627591762604667340586474018791460569876192963916923493866327471665387546146248173784475886364412283275226141451631481452288592453297183451620615725628487815) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((19872024759 : Int) * 1099511627776 - (79488099035 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G007082P08AtanUp - q11EdgeS001G007082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((2231627591762604667340586474018791460569876192963916923493866327471665387546146248173784475886364412283275226141451631481452288592453297183451620615725628487815 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2231627591790728500030383248031308270013082828212406044161135052569755532595411222168811744358028249965774225309630512303925040858118387996346328778049996683399 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G007082P08AtanDown * q11EdgeS001G007082P08AtanH0) + ((q11EdgeS001G007082P08AtanDown * q11EdgeS001G007082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G007082P08AtanUp - q11EdgeS001G007082P08AtanDown)) = N3.frac (2231627591790728500030383248031308270013082828212406044161135052569755532595411222168811744358028249965774225309630512303925040858118387996346328778049996683399) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G007082P08AtanSeries.lo = N3.frac (2231627591762597657781964071046057044618537212917292466594173267935364588644724679623650535148088490514773875938911566135805395553868601639954030502808148019065) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40e3cd09fbe92bf3
  have hBridge52 : q11EdgeS001G007082P08AtanSeries.hi = N3.frac (2231627591790728500030383248031308270013082828212406044161135052569755532595411222168811744358028249965774225309630512303925040858118387996346328778049996683399) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2dd8692470fe2329
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (2231627591762597657781964071046057044618537212917292466594173267935364588644724679623650535148088490514773875938911566135805395553868601639954030502808148019065 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2231627591762597657781964071046057044618537212917292466594173267935364588644724679623650535148088490514773875938911566135805395553868601639954030502808148019065 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G007082P08AtanDown * q11EdgeS001G007082P08AtanH0) - ((q11EdgeS001G007082P08AtanDown * q11EdgeS001G007082P08AtanP6) / (13 : Rat))) = q11EdgeS001G007082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (2231627591790728500030383248031308270013082828212406044161135052569755532595411222168811744358028249965774225309630512303925040858118387996346328778049996683399 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2231627591790728500030383248031308270013082828212406044161135052569755532595411222168811744358028249965774225309630512303925040858118387996346328778049996683399 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G007082P08AtanDown * q11EdgeS001G007082P08AtanH0) + ((q11EdgeS001G007082P08AtanDown * q11EdgeS001G007082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G007082P08AtanUp - q11EdgeS001G007082P08AtanDown)) = q11EdgeS001G007082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1df18fd91b0f0683 : q11EdgeS001G007082P08AtanShifted.lo = N3.frac (2231627591762597657781964071046057044618537212917292466594173267935364588644724679623650535148088490514773875938911566135805395553868601639954030502808148019065) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G007082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eaa7d75973f1ff2c : q11EdgeS001G007082P08AtanShifted.hi = N3.frac (2231627591790728500030383248031308270013082828212406044161135052569755532595411222168811744358028249965774225309630512303925040858118387996346328778049996683399) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G007082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P08AtanShifted_exact : atanS q11EdgeS001G007082P08AtanReduced = q11EdgeS001G007082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G007082P08AtanReduced q11EdgeS001G007082P08AtanRatio q11EdgeS001G007082P08AtanIndex q11EdgeS001G007082P08AtanSeries q11EdgeS001G007082P08AtanShifted
    q11EdgeS001G007082P08AtanIndex_exact q11EdgeS001G007082P08AtanRatio_exact q11EdgeS001G007082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P08AtanSeries.lo = N3.frac (2231627591762597657781964071046057044618537212917292466594173267935364588644724679623650535148088490514773875938911566135805395553868601639954030502808148019065) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40e3cd09fbe92bf3
  have hBridge5 : q11EdgeS001G007082P08AtanSeries.hi = N3.frac (2231627591790728500030383248031308270013082828212406044161135052569755532595411222168811744358028249965774225309630512303925040858118387996346328778049996683399) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2dd8692470fe2329
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2231627591762597657781964071046057044618537212917292466594173267935364588644724679623650535148088490514773875938911566135805395553868601639954030502808148019065 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2231627591762597657781964071046057044618537212917292466594173267935364588644724679623650535148088490514773875938911566135805395553868601639954030502808148019065 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G007082P08AtanSeries.lo) = N3.frac (2231627591762597657781964071046057044618537212917292466594173267935364588644724679623650535148088490514773875938911566135805395553868601639954030502808148019065) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2231627591790728500030383248031308270013082828212406044161135052569755532595411222168811744358028249965774225309630512303925040858118387996346328778049996683399 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2231627591790728500030383248031308270013082828212406044161135052569755532595411222168811744358028249965774225309630512303925040858118387996346328778049996683399 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G007082P08AtanSeries.hi) = N3.frac (2231627591790728500030383248031308270013082828212406044161135052569755532595411222168811744358028249965774225309630512303925040858118387996346328778049996683399) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G007082P08AtanShifted.lo = N3.frac (2231627591762597657781964071046057044618537212917292466594173267935364588644724679623650535148088490514773875938911566135805395553868601639954030502808148019065) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1df18fd91b0f0683
  have hBridge17 : q11EdgeS001G007082P08AtanShifted.hi = N3.frac (2231627591790728500030383248031308270013082828212406044161135052569755532595411222168811744358028249965774225309630512303925040858118387996346328778049996683399) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eaa7d75973f1ff2c
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (2231627591762597657781964071046057044618537212917292466594173267935364588644724679623650535148088490514773875938911566135805395553868601639954030502808148019065 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2231627591762597657781964071046057044618537212917292466594173267935364588644724679623650535148088490514773875938911566135805395553868601639954030502808148019065 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G007082P08AtanSeries.lo) = q11EdgeS001G007082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (2231627591790728500030383248031308270013082828212406044161135052569755532595411222168811744358028249965774225309630512303925040858118387996346328778049996683399 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2231627591790728500030383248031308270013082828212406044161135052569755532595411222168811744358028249965774225309630512303925040858118387996346328778049996683399 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G007082P08AtanSeries.hi) = q11EdgeS001G007082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G007082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9971e8b301c7491e : q11EdgeS001G007082P08AtanPositive.lo = N3.frac (4419450003884664493337277207930933745835627656592422637993463843286168754342779561805976050956028548143311791771451864275424573784035653624615875323719624582004421843157718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G007082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9c4b5a440b98cfeb : q11EdgeS001G007082P08AtanPositive.hi = N3.frac (4419450003887347259527141517459813186400758412593172631918836218887161771542655712490777877963132798849501014000218930886008432414937411244619897755089927428398264402227030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G007082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P08AtanPositive_exact : atanP q11EdgeS001G007082P08AtanMagnitude = q11EdgeS001G007082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G007082P08AtanMagnitude q11EdgeS001G007082P08AtanReduced q11EdgeS001G007082P08AtanShifted q11EdgeS001G007082P08AtanPositive
    q11EdgeS001G007082P08AtanReduced_exact q11EdgeS001G007082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P08AtanMagnitude = N3.frac (5772699387346114067759) (417331557950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (417331557950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417331557949999999999 rfl
  have hInt7 : (1 : Int) * 417331557950000000000 < (5772699387346114067759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5355367829396114067758 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G007082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G007082P08AtanShifted.lo = N3.frac (2231627591762597657781964071046057044618537212917292466594173267935364588644724679623650535148088490514773875938911566135805395553868601639954030502808148019065) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1df18fd91b0f0683
  have hBridge24 : q11EdgeS001G007082P08AtanShifted.hi = N3.frac (2231627591790728500030383248031308270013082828212406044161135052569755532595411222168811744358028249965774225309630512303925040858118387996346328778049996683399) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eaa7d75973f1ff2c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2231627591790728500030383248031308270013082828212406044161135052569755532595411222168811744358028249965774225309630512303925040858118387996346328778049996683399 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4419450003884664493337277207930933745835627656592422637993463843286168754342779561805976050956028548143311791771451864275424573784035653624615875323719624582004421843157718057 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G007082P08AtanShifted.hi) = N3.frac (4419450003884664493337277207930933745835627656592422637993463843286168754342779561805976050956028548143311791771451864275424573784035653624615875323719624582004421843157718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2231627591762597657781964071046057044618537212917292466594173267935364588644724679623650535148088490514773875938911566135805395553868601639954030502808148019065 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4419450003887347259527141517459813186400758412593172631918836218887161771542655712490777877963132798849501014000218930886008432414937411244619897755089927428398264402227030999 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G007082P08AtanShifted.lo) = N3.frac (4419450003887347259527141517459813186400758412593172631918836218887161771542655712490777877963132798849501014000218930886008432414937411244619897755089927428398264402227030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G007082P08AtanPositive.lo = N3.frac (4419450003884664493337277207930933745835627656592422637993463843286168754342779561805976050956028548143311791771451864275424573784035653624615875323719624582004421843157718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9971e8b301c7491e
  have hBridge46 : q11EdgeS001G007082P08AtanPositive.hi = N3.frac (4419450003887347259527141517459813186400758412593172631918836218887161771542655712490777877963132798849501014000218930886008432414937411244619897755089927428398264402227030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c4b5a440b98cfeb
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4419450003884664493337277207930933745835627656592422637993463843286168754342779561805976050956028548143311791771451864275424573784035653624615875323719624582004421843157718057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4419450003884664493337277207930933745835627656592422637993463843286168754342779561805976050956028548143311791771451864275424573784035653624615875323719624582004421843157718057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G007082P08AtanShifted.hi) = q11EdgeS001G007082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4419450003887347259527141517459813186400758412593172631918836218887161771542655712490777877963132798849501014000218930886008432414937411244619897755089927428398264402227030999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4419450003887347259527141517459813186400758412593172631918836218887161771542655712490777877963132798849501014000218930886008432414937411244619897755089927428398264402227030999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G007082P08AtanShifted.lo) = q11EdgeS001G007082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G007082P08AtanValue_exact : atanI q11EdgeS001G007082P08AtanArgument = q11EdgeS001G007082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G007082P08AtanArgument q11EdgeS001G007082P08AtanMagnitude q11EdgeS001G007082P08AtanPositive q11EdgeS001G007082P08AtanValue
    q11EdgeS001G007082P08AtanMagnitude_exact q11EdgeS001G007082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P08AtanArgument = N3.frac (5772699387346114067759) (417331557950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (417331557950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417331557949999999999 rfl
  have hInt7 : (0 : Int) * 417331557950000000000 ≤ (5772699387346114067759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5772699387346114067759 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G007082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G007082P08AtanPositive.lo = N3.frac (4419450003884664493337277207930933745835627656592422637993463843286168754342779561805976050956028548143311791771451864275424573784035653624615875323719624582004421843157718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9971e8b301c7491e
  have hBridge10 : q11EdgeS001G007082P08AtanPositive.hi = N3.frac (4419450003887347259527141517459813186400758412593172631918836218887161771542655712490777877963132798849501014000218930886008432414937411244619897755089927428398264402227030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c4b5a440b98cfeb
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1647758773986 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4419450003884664493337277207930933745835627656592422637993463843286168754342779561805976050956028548143311791771451864275424573784035653624615875323719624582004421843157718057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 706589154993410878138245838029730803365486918218120732671030805296826075877660408039605372059287846661338974782716962873357536275636874316705051880947595200112748749737951232 rfl
  have hInt13 : (4419450003884664493337277207930933745835627656592422637993463843286168754342779561805976050956028548143311791771451864275424573784035653624615875323719624582004421843157718057 : Int) * 1099511627776 < ((1647758773986 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2242408443660223332556636759842253272866485901062076336174466388220980861303310898454732654117119208515894838947801905098846290146551276285038618624321243199887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G007082P08AtanPositive.lo) = N3.frac (1647758773986) 1099511627776 := root129_rdn_cert (1647758773986 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1647758773988 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4419450003887347259527141517459813186400758412593172631918836218887161771542655712490777877963132798849501014000218930886008432414937411244619897755089927428398264402227030999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 707324176699901110107904617184909603799619796646216227817432235224411123744203018105220355973790042103185223595875607915012005363483086898540310240258680505878453218101428223 rfl
  have hInt17 : (4419450003887347259527141517459813186400758412593172631918836218887161771542655712490777877963132798849501014000218930886008432414937411244619897755089927428398264402227030999 : Int) * 1099511627776 ≤ (1647758773988 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2241673421953733100586977980687074472432353022633980841028064958293395813436768288389117670202617013074048590134643260057191821058705063703203360265010157894121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G007082P08AtanPositive.hi) = N3.frac (1647758773988) 1099511627776 := root129_rup_cert (1647758773988 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G007082P08AtanValue.lo = N3.frac (823879386993) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G007082P08AtanValue.hi = N3.frac (411939693497) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1647758773986 : Int) * 549755813888 = (823879386993 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G007082P08AtanPositive.lo) = q11EdgeS001G007082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1647758773988 : Int) * 274877906944 = (411939693497 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G007082P08AtanPositive.hi) = q11EdgeS001G007082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G007082P08 : EV := ⟨⟨((-946597284075 : Rat) / 1099511627776), ((-473298641029 : Rat) / 549755813888)⟩, ⟨((318815949043 : Rat) / 2199023255552), ((318815952539 : Rat) / 2199023255552)⟩, ⟨((823879386993 : Rat) / 549755813888), ((411939693497 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G007082P08AtU_exact : edge q11EdgeS001G007082P08U q11EdgeS001G007082Y = q11EdgeS001G007082P08 := by
  refine q11Edge082_exact q11EdgeS001G007082P08U q11EdgeS001G007082Y q11EdgeS001G007082P08LogArgument q11EdgeS001G007082P08AtanArgument q11EdgeS001G007082P08LogValue q11EdgeS001G007082P08AtanValue q11EdgeS001G007082P08
    q11EdgeS001G007082P08LogArgument_exact q11EdgeS001G007082P08AtanArgument_exact q11EdgeS001G007082P08LogValue_exact q11EdgeS001G007082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P08U = N3.frac (5772699387346114067759) (5006642345846226205000) := rfl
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
  have hInt18 : (0 : Int) * 5006642345846226205000 ≤ (5772699387346114067759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5772699387346114067759 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G007082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001328469169245241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001328469169245240 rfl
  have hInt22 : (0 : Int) * 1001328469169245241 ≤ (83466311590000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83466311590000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G007082P08LogValue.lo = N3.frac (318815949043) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G007082P08LogValue.hi = N3.frac (318815952539) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (318815949043 : Int) * (2199023255552 : Int) = (318815949043 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P08LogValue.lo) = N3.frac (318815949043) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (318815952539 : Int) * (2199023255552 : Int) = (318815952539 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P08LogValue.hi) = N3.frac (318815952539) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G007082P08AtanValue.lo = N3.frac (823879386993) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G007082P08AtanValue.hi = N3.frac (411939693497) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((318815949043 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1880207306509 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1880207306509) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11009722950747270653692514140160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5772699387346114067759 : Int) * (-1880207306509 : Int) * (11009722950747270653692514140160000 : Int) = (-10853871566368191609069022907743331 : Int) * 5006642345846226205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P08LogValue.lo) - (1 : Rat))) = N3.frac (-10853871566368191609069022907743331) (11009722950747270653692514140160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4300673027635652599098638336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (83466311590000000 : Int) * (823879386993 : Int) * (4300673027635652599098638336 : Int) = (537235731463561962100546875 : Int) * 1001328469169245241 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G007082Y * q11EdgeS001G007082P08AtanValue.lo) = N3.frac (537235731463561962100546875) (4300673027635652599098638336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11009722950747270653692514140160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4300673027635652599098638336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11009722950747270653692514140160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10853871566368191609069022907743331 : Int) * 4300673027635652599098638336 + (537235731463561962100546875 : Int) * 11009722950747270653692514140160000) * (11009722950747270653692514140160000 : Int) = (-9478548093821472986091622907743331 : Int) * 11009722950747270653692514140160000 * 4300673027635652599098638336 := rfl
  have hBridge57 : ((q11EdgeS001G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P08AtanValue.lo)) = N3.frac (-9478548093821472986091622907743331) (11009722950747270653692514140160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((318815952539 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1880207303013 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1880207303013) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11009722950747270653692514140160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5772699387346114067759 : Int) * (-1880207303013 : Int) * (11009722950747270653692514140160000 : Int) = (-10853871546186834550907008126857867 : Int) * 5006642345846226205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P08LogValue.hi) - (1 : Rat))) = N3.frac (-10853871546186834550907008126857867) (11009722950747270653692514140160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2150336513817826299549319168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (83466311590000000 : Int) * (411939693497 : Int) * (2150336513817826299549319168 : Int) = (268617865732107021329921875 : Int) * 1001328469169245241 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G007082Y * q11EdgeS001G007082P08AtanValue.hi) = N3.frac (268617865732107021329921875) (2150336513817826299549319168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11009722950747270653692514140160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2150336513817826299549319168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11009722950747270653692514140160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10853871546186834550907008126857867 : Int) * 2150336513817826299549319168 + (268617865732107021329921875 : Int) * 11009722950747270653692514140160000) * (11009722950747270653692514140160000 : Int) = (-9478548073638446601697808126857867 : Int) * 11009722950747270653692514140160000 * 2150336513817826299549319168 := rfl
  have hBridge77 : ((q11EdgeS001G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P08AtanValue.hi)) = N3.frac (-9478548073638446601697808126857867) (11009722950747270653692514140160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11009722950747270653692514140160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-946597284075 : Int) * 11009722950747270653692514140160000 ≤ (-9478548093821472986091622907743331 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4811661224672043663549743333638144 rfl
  have hInt80 : (-9478548093821472986091622907743331 : Int) * 1099511627776 < ((-946597284075 : Int)+1) * 11009722950747270653692514140160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6198061726075226990142770806521855 rfl
  have hBridge81 : (rdn ((q11EdgeS001G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P08AtanValue.lo))) = N3.frac (-946597284075) 1099511627776 := root129_rdn_cert (-946597284075 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11009722950747270653692514140160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-946597282058 : Int)-1) * 11009722950747270653692514140160000 < (-9478548073638446601697808126857867 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 682385868973578577066530028126207 rfl
  have hInt84 : (-9478548073638446601697808126857867 : Int) * 1099511627776 ≤ (-946597282058 : Int) * 11009722950747270653692514140160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10327337081773692076625984112033792 rfl
  have hBridge85 : (rup ((q11EdgeS001G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P08AtanValue.hi))) = N3.frac (-946597282058) 1099511627776 := root129_rup_cert (-946597282058 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G007082P08.g.lo = N3.frac (-946597284075) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-946597284075 : Int) * 1099511627776 = (-946597284075 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P08AtanValue.lo))) = q11EdgeS001G007082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G007082P08.g.hi = N3.frac (-473298641029) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-946597282058 : Int) * 549755813888 = (-473298641029 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P08AtanValue.hi))) = q11EdgeS001G007082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G007082P08.l.lo = N3.frac (318815949043) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (318815949043 : Int) * 2199023255552 = (318815949043 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P08LogValue.lo) = q11EdgeS001G007082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G007082P08.l.hi = N3.frac (318815952539) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (318815952539 : Int) * 2199023255552 = (318815952539 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P08LogValue.hi) = q11EdgeS001G007082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G007082P08.a.lo = N3.frac (823879386993) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (823879386993 : Int) * 549755813888 = (823879386993 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G007082P08AtanValue.lo = q11EdgeS001G007082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G007082P08.a.hi = N3.frac (411939693497) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (411939693497 : Int) * 274877906944 = (411939693497 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G007082P08AtanValue.hi = q11EdgeS001G007082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G007082P08_exact : edge (q11EdgeS001G007082X - pinnedEdge 8) q11EdgeS001G007082Y = q11EdgeS001G007082P08 := by
  rw [q11EdgeS001G007082P08U_exact]
  exact q11EdgeS001G007082P08AtU_exact

end Li2Lean.P0.Q11Data
end
