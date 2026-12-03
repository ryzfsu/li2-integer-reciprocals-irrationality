/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G018.Coordinates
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
def q11EdgeS001G018082P07U : Rat := ((799268306375261314787 : Rat) / 626259954222662080625)
def q11EdgeS001G018082P07LogArgument : Rat := ((642959404287892472523574098519667904855369 : Rat) / 392201530262970804789091984648254000390625)
def q11EdgeS001G018082P07AtanArgument : Rat := ((799268306375261314787 : Rat) / 64261798231250000000)
theorem q11EdgeS001G018082P07U_exact : q11EdgeS001G018082X - pinnedEdge 7 = q11EdgeS001G018082P07U := by
  have hBridge1 : q11EdgeS001G018082X = N3.frac (12030486039006049243921) (5010079633781296645000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (626259954222662080625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030486039006049243921 : Int) * 32 - (36 : Int) * 5010079633781296645000) * (626259954222662080625 : Int) = (799268306375261314787 : Int) * 5010079633781296645000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G018082X - pinnedEdge 7) = N3.frac (799268306375261314787) (626259954222662080625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G018082P07U = N3.frac (799268306375261314787) (626259954222662080625) := rfl
  have hInt9 : (626259954222662080625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (626259954222662080625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (799268306375261314787 : Int) * 626259954222662080625 = (799268306375261314787 : Int) * 626259954222662080625 := rfl
  have hBridge12 : (q11EdgeS001G018082X - pinnedEdge 7) = q11EdgeS001G018082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G018082P07LogArgument_exact : q11EdgeS001G018082P07U ^ 2 + q11EdgeS001G018082Y ^ 2 = q11EdgeS001G018082P07LogArgument := by
  have hBridge1 : q11EdgeS001G018082P07U = N3.frac (799268306375261314787) (626259954222662080625) := rfl
  have hInt2 : (626259954222662080625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (626259954222662080625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (392201530262970804789091984648254000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (799268306375261314787 : Int) * (799268306375261314787 : Int) * (392201530262970804789091984648254000390625 : Int) = (638829825575978586895097536019667904855369 : Int) * 626259954222662080625 * 626259954222662080625 := rfl
  have hBridge6 : (q11EdgeS001G018082P07U * q11EdgeS001G018082P07U) = N3.frac (638829825575978586895097536019667904855369) (392201530262970804789091984648254000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P07U ^ 2) = (q11EdgeS001G018082P07U * q11EdgeS001G018082P07U) := pow_two q11EdgeS001G018082P07U
  have hBridge8 : (q11EdgeS001G018082P07U ^ 2) = N3.frac (638829825575978586895097536019667904855369) (392201530262970804789091984648254000390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082Y = N3.frac (102818877170000000) (1002015926756259329) := rfl
  have hInt10 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1004035917473205260260075480699530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (102818877170000000 : Int) * (102818877170000000 : Int) * (1004035917473205260260075480699530241 : Int) = (10571721502499547208900000000000000 : Int) * 1002015926756259329 * 1002015926756259329 := rfl
  have hBridge14 : (q11EdgeS001G018082Y * q11EdgeS001G018082Y) = N3.frac (10571721502499547208900000000000000) (1004035917473205260260075480699530241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G018082Y ^ 2) = (q11EdgeS001G018082Y * q11EdgeS001G018082Y) := pow_two q11EdgeS001G018082Y
  have hBridge16 : (q11EdgeS001G018082Y ^ 2) = N3.frac (10571721502499547208900000000000000) (1004035917473205260260075480699530241) := hBridge15.trans hBridge14
  have hInt17 : (392201530262970804789091984648254000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1004035917473205260260075480699530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (392201530262970804789091984648254000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((638829825575978586895097536019667904855369 : Int) * 1004035917473205260260075480699530241 + (10571721502499547208900000000000000 : Int) * 392201530262970804789091984648254000390625) * (392201530262970804789091984648254000390625 : Int) = (642959404287892472523574098519667904855369 : Int) * 392201530262970804789091984648254000390625 * 1004035917473205260260075480699530241 := rfl
  have hBridge21 : ((q11EdgeS001G018082P07U ^ 2) + (q11EdgeS001G018082Y ^ 2)) = N3.frac (642959404287892472523574098519667904855369) (392201530262970804789091984648254000390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G018082P07LogArgument = N3.frac (642959404287892472523574098519667904855369) (392201530262970804789091984648254000390625) := rfl
  have hInt23 : (392201530262970804789091984648254000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (392201530262970804789091984648254000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (642959404287892472523574098519667904855369 : Int) * 392201530262970804789091984648254000390625 = (642959404287892472523574098519667904855369 : Int) * 392201530262970804789091984648254000390625 := rfl
  have hBridge26 : ((q11EdgeS001G018082P07U ^ 2) + (q11EdgeS001G018082Y ^ 2)) = q11EdgeS001G018082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G018082P07AtanArgument_exact : q11EdgeS001G018082P07U / q11EdgeS001G018082Y = q11EdgeS001G018082P07AtanArgument := by
  have hBridge1 : q11EdgeS001G018082P07U = N3.frac (799268306375261314787) (626259954222662080625) := rfl
  have hBridge2 : q11EdgeS001G018082Y = N3.frac (102818877170000000) (1002015926756259329) := rfl
  have hInt3 : (626259954222662080625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (64261798231250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (102818877170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (799268306375261314787 : Int) * 1002015926756259329 * (64261798231250000000 : Int) = (799268306375261314787 : Int) * 626259954222662080625 * (102818877170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G018082P07U / q11EdgeS001G018082Y) = N3.frac (799268306375261314787) (64261798231250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G018082P07AtanArgument = N3.frac (799268306375261314787) (64261798231250000000) := rfl
  have hInt10 : (64261798231250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (64261798231250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (799268306375261314787 : Int) * 64261798231250000000 = (799268306375261314787 : Int) * 64261798231250000000 := rfl
  have hBridge13 : (q11EdgeS001G018082P07U / q11EdgeS001G018082Y) = q11EdgeS001G018082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G018082P07LogK : Int := 1
def q11EdgeS001G018082P07LogDown : Rat := ((225311888995 : Rat) / 274877906944)
def q11EdgeS001G018082P07LogUp : Rat := ((901247555981 : Rat) / 1099511627776)
def q11EdgeS001G018082P07LogY : Rat := ((-49566017949 : Rat) / 500189795939)
theorem q11EdgeS001G018082P07LogK_exact : logRed q11EdgeS001G018082P07LogArgument = q11EdgeS001G018082P07LogK := by
  have hBridge1 : q11EdgeS001G018082P07LogArgument = N3.frac (642959404287892472523574098519667904855369) (392201530262970804789091984648254000390625) := rfl
  have hInt2 : (392201530262970804789091984648254000390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-94005471005702685610170259769516905811521 : Int) * 642959404287892472523574098519667904855369 + (154108785850741671965048120550076893647562 : Int) * 392201530262970804789091984648254000390625 = 1 := rfl
  have hBridge4 : q11EdgeS001G018082P07LogArgument.num = (642959404287892472523574098519667904855369 : Int) ∧ q11EdgeS001G018082P07LogArgument.den = (392201530262970804789091984648254000390625 : Nat) := N3.canonical hInt2 (-94005471005702685610170259769516905811521) (154108785850741671965048120550076893647562) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 642959404287892472523574098519667904855369 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (642959404287892472523574098519667904855369 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 642959404287892472523574098519667904855369 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 392201530262970804789091984648254000390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (392201530262970804789091984648254000390625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 392201530262970804789091984648254000390625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (392201530262970804789091984648254000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (392201530262970804789091984648254000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (642959404287892472523574098519667904855369 : Int) * 1 * (392201530262970804789091984648254000390625 : Int) = (642959404287892472523574098519667904855369 : Int) * 392201530262970804789091984648254000390625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G018082P07LogArgument / pow2z (0 : Int)) = N3.frac (642959404287892472523574098519667904855369) (392201530262970804789091984648254000390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (392201530262970804789091984648254000390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392201530262970804789091984648254000390624 rfl
  have hInt41 : (4 : Int) * 392201530262970804789091984648254000390625 < (642959404287892472523574098519667904855369 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360072091811794198414354356965987713003606 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G018082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G018082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G018082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 642959404287892472523574098519667904855369 : Int) - (Nat.log2 392201530262970804789091984648254000390625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G018082P07LogArgument (0) he hBridge42
theorem q11EdgeS001G018082P07LogDown_exact : rdn (q11EdgeS001G018082P07LogArgument / pow2z q11EdgeS001G018082P07LogK) = q11EdgeS001G018082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G018082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G018082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G018082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P07LogArgument = N3.frac (642959404287892472523574098519667904855369) (392201530262970804789091984648254000390625) := rfl
  have hInt10 : (392201530262970804789091984648254000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (784403060525941609578183969296508000781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (642959404287892472523574098519667904855369 : Int) * 1 * (784403060525941609578183969296508000781250 : Int) = (642959404287892472523574098519667904855369 : Int) * 392201530262970804789091984648254000390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P07LogArgument / pow2z q11EdgeS001G018082P07LogK) = N3.frac (642959404287892472523574098519667904855369) (784403060525941609578183969296508000781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (784403060525941609578183969296508000781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (901247555980 : Int) * 784403060525941609578183969296508000781250 ≤ (642959404287892472523574098519667904855369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231037572326650541418654365852769933754344 rfl
  have hInt18 : (642959404287892472523574098519667904855369 : Int) * 1099511627776 < ((901247555980 : Int)+1) * 784403060525941609578183969296508000781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 553365488199291068159529603443738067026905 rfl
  have hBridge19 : (rdn (q11EdgeS001G018082P07LogArgument / pow2z q11EdgeS001G018082P07LogK)) = N3.frac (901247555980) 1099511627776 := root129_rdn_cert (901247555980 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G018082P07LogDown = N3.frac (225311888995) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901247555980 : Int) * 274877906944 = (225311888995 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G018082P07LogArgument / pow2z q11EdgeS001G018082P07LogK)) = q11EdgeS001G018082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G018082P07LogUp_exact : rup (q11EdgeS001G018082P07LogArgument / pow2z q11EdgeS001G018082P07LogK) = q11EdgeS001G018082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G018082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G018082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G018082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P07LogArgument = N3.frac (642959404287892472523574098519667904855369) (392201530262970804789091984648254000390625) := rfl
  have hInt10 : (392201530262970804789091984648254000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (784403060525941609578183969296508000781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (642959404287892472523574098519667904855369 : Int) * 1 * (784403060525941609578183969296508000781250 : Int) = (642959404287892472523574098519667904855369 : Int) * 392201530262970804789091984648254000390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P07LogArgument / pow2z q11EdgeS001G018082P07LogK) = N3.frac (642959404287892472523574098519667904855369) (784403060525941609578183969296508000781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (784403060525941609578183969296508000781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((901247555981 : Int)-1) * 784403060525941609578183969296508000781250 < (642959404287892472523574098519667904855369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231037572326650541418654365852769933754343 rfl
  have hInt18 : (642959404287892472523574098519667904855369 : Int) * 1099511627776 ≤ (901247555981 : Int) * 784403060525941609578183969296508000781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 553365488199291068159529603443738067026906 rfl
  have hBridge19 : (rup (q11EdgeS001G018082P07LogArgument / pow2z q11EdgeS001G018082P07LogK)) = N3.frac (901247555981) 1099511627776 := root129_rup_cert (901247555981 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G018082P07LogUp = N3.frac (901247555981) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901247555981 : Int) * 1099511627776 = (901247555981 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G018082P07LogArgument / pow2z q11EdgeS001G018082P07LogK)) = q11EdgeS001G018082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G018082P07LogY_exact : logCoordinate q11EdgeS001G018082P07LogDown = q11EdgeS001G018082P07LogY := by
  have hBridge1 : q11EdgeS001G018082P07LogDown = N3.frac (225311888995) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((225311888995 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-49566017949 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G018082P07LogDown - (1 : Rat)) = N3.frac (-49566017949) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((225311888995 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (500189795939 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G018082P07LogDown + (1 : Rat)) = N3.frac (500189795939) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (500189795939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (500189795939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-49566017949 : Int) * 274877906944 * (500189795939 : Int) = (-49566017949 : Int) * 274877906944 * (500189795939 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G018082P07LogDown - (1 : Rat)) / (q11EdgeS001G018082P07LogDown + (1 : Rat))) = N3.frac (-49566017949) (500189795939) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G018082P07LogDown = ((q11EdgeS001G018082P07LogDown - (1 : Rat)) / (q11EdgeS001G018082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G018082P07LogDown = N3.frac (-49566017949) (500189795939) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G018082P07LogY = N3.frac (-49566017949) (500189795939) := rfl
  have hInt23 : (500189795939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (500189795939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-49566017949 : Int) * 500189795939 = (-49566017949 : Int) * 500189795939 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G018082P07LogDown = q11EdgeS001G018082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G018082P07LogH0 : Rat := ((54092692595347501852018579108261132744566318981472112176065782900171489874549425439446732451279624675196161596855639476 : Rat) / 53915168473500249361440101535113932233547449087523518111555254584610363596711431065383684219736682159577185885178743055)
def q11EdgeS001G018082P07LogH1 : Rat := ((216775685429989451918890268878929629297650996343931953306923450291900855299611859157708533753463 : Rat) / 646491122970143931902518361894036390782637756986190745016749293285589108347378550207560699431365)
def q11EdgeS001G018082P07LogH2 : Rat := ((173484420661843578007100135176929124013719546988989664380874653855096736 : Rat) / 861334128971359103645449766030375349748549916786315929560244605103909855)
def q11EdgeS001G018082P07LogH3 : Rat := ((693845514150120983059674720776371349339867012071 : Rat) / 4819811305303058433522912441409675971675448321757)
def q11EdgeS001G018082P07LogH4 : Rat := ((2774199262794368381308340 : Rat) / 24768793364188347628280379)
def q11EdgeS001G018082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G018082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G018082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G018082P07LogP1 : Rat := ((2456790135320590166601 : Rat) / 250189831961498460891721)
def q11EdgeS001G018082P07LogP2 : Rat := ((6035817769008563742469464617191256935893201 : Rat) / 62594952016922836798998862875450337294486341841)
def q11EdgeS001G018082P07LogP3 : Rat := ((14828737553492971957157392795041045169133363380130733085333179801 : Rat) / 15660620526751983702644541200552279086337271214296653264731720092798361)
def q11EdgeS001G018082P07LogP4 : Rat := ((36431096140679515738932742290404626282157259369081071243188253536265289996995678026401 : Rat) / 3918128018000872314560717344812341762319016709007216636465147232033873383923506364894307269281)
def q11EdgeS001G018082P07LogP5 : Rat := ((89503557617337457645184690771655840481180298800092638860312356013904701595130678128368669562095851466433001 : Rat) / 980275790427277261117092755183889676973589983409518511119186446992915701758389655734248803995212402901403379730522601)
def q11EdgeS001G018082P07LogP6 : Rat := ((219891457430372731356594496693337147669197224396916204235573698760030258690432346618556545574771676446418907231599840949794399601 : Rat) / 245255035282925579494270644303486402551729079377857756448525109409157939110450046649780617739617692390244671747621955663205450033375804286321)
theorem q11EdgeS001G018082P07LogH6_exact : hsum (q11EdgeS001G018082P07LogY ^ 2) 6 0 = q11EdgeS001G018082P07LogH6 := by
  have hBridge1 : q11EdgeS001G018082P07LogY = N3.frac (-49566017949) (500189795939) := rfl
  have hInt2 : (500189795939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500189795939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250189831961498460891721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49566017949 : Int) * (-49566017949 : Int) * (250189831961498460891721 : Int) = (2456790135320590166601 : Int) * 500189795939 * 500189795939 := rfl
  have hBridge6 : (q11EdgeS001G018082P07LogY * q11EdgeS001G018082P07LogY) = N3.frac (2456790135320590166601) (250189831961498460891721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P07LogY ^ 2) = (q11EdgeS001G018082P07LogY * q11EdgeS001G018082P07LogY) := pow_two q11EdgeS001G018082P07LogY
  have hBridge8 : (q11EdgeS001G018082P07LogY ^ 2) = N3.frac (2456790135320590166601) (250189831961498460891721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G018082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G018082P07LogH5_exact : hsum (q11EdgeS001G018082P07LogY ^ 2) 5 1 = q11EdgeS001G018082P07LogH5 := by
  have hBridge1 : q11EdgeS001G018082P07LogY = N3.frac (-49566017949) (500189795939) := rfl
  have hInt2 : (500189795939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500189795939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250189831961498460891721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49566017949 : Int) * (-49566017949 : Int) * (250189831961498460891721 : Int) = (2456790135320590166601 : Int) * 500189795939 * 500189795939 := rfl
  have hBridge6 : (q11EdgeS001G018082P07LogY * q11EdgeS001G018082P07LogY) = N3.frac (2456790135320590166601) (250189831961498460891721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P07LogY ^ 2) = (q11EdgeS001G018082P07LogY * q11EdgeS001G018082P07LogY) := pow_two q11EdgeS001G018082P07LogY
  have hBridge8 : (q11EdgeS001G018082P07LogY ^ 2) = N3.frac (2456790135320590166601) (250189831961498460891721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (250189831961498460891721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2456790135320590166601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 250189831961498460891721 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G018082P07LogY ^ 2) * q11EdgeS001G018082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G018082P07LogY ^ 2) * q11EdgeS001G018082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G018082P07LogY ^ 2) * q11EdgeS001G018082P07LogH6)) = q11EdgeS001G018082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P07LogY ^ 2) 5 0 q11EdgeS001G018082P07LogH6 q11EdgeS001G018082P07LogH5 q11EdgeS001G018082P07LogH6_exact hBridge32
theorem q11EdgeS001G018082P07LogH4_exact : hsum (q11EdgeS001G018082P07LogY ^ 2) 4 2 = q11EdgeS001G018082P07LogH4 := by
  have hBridge1 : q11EdgeS001G018082P07LogY = N3.frac (-49566017949) (500189795939) := rfl
  have hInt2 : (500189795939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500189795939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250189831961498460891721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49566017949 : Int) * (-49566017949 : Int) * (250189831961498460891721 : Int) = (2456790135320590166601 : Int) * 500189795939 * 500189795939 := rfl
  have hBridge6 : (q11EdgeS001G018082P07LogY * q11EdgeS001G018082P07LogY) = N3.frac (2456790135320590166601) (250189831961498460891721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P07LogY ^ 2) = (q11EdgeS001G018082P07LogY * q11EdgeS001G018082P07LogY) := pow_two q11EdgeS001G018082P07LogY
  have hBridge8 : (q11EdgeS001G018082P07LogY ^ 2) = N3.frac (2456790135320590166601) (250189831961498460891721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P07LogH4 = N3.frac (2774199262794368381308340) (24768793364188347628280379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (250189831961498460891721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2752088151576483069808931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2456790135320590166601 : Int) * (1 : Int) * (2752088151576483069808931 : Int) = (2456790135320590166601 : Int) * 250189831961498460891721 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G018082P07LogY ^ 2) * q11EdgeS001G018082P07LogH5) = N3.frac (2456790135320590166601) (2752088151576483069808931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2752088151576483069808931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24768793364188347628280379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2752088151576483069808931 + (2456790135320590166601 : Int) * 9) * (24768793364188347628280379 : Int) = (2774199262794368381308340 : Int) * 9 * 2752088151576483069808931 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G018082P07LogY ^ 2) * q11EdgeS001G018082P07LogH5)) = N3.frac (2774199262794368381308340) (24768793364188347628280379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24768793364188347628280379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24768793364188347628280379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2774199262794368381308340 : Int) * 24768793364188347628280379 = (2774199262794368381308340 : Int) * 24768793364188347628280379 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G018082P07LogY ^ 2) * q11EdgeS001G018082P07LogH5)) = q11EdgeS001G018082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P07LogY ^ 2) 4 1 q11EdgeS001G018082P07LogH5 q11EdgeS001G018082P07LogH4 q11EdgeS001G018082P07LogH5_exact hBridge32
theorem q11EdgeS001G018082P07LogH3_exact : hsum (q11EdgeS001G018082P07LogY ^ 2) 3 3 = q11EdgeS001G018082P07LogH3 := by
  have hBridge1 : q11EdgeS001G018082P07LogY = N3.frac (-49566017949) (500189795939) := rfl
  have hInt2 : (500189795939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500189795939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250189831961498460891721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49566017949 : Int) * (-49566017949 : Int) * (250189831961498460891721 : Int) = (2456790135320590166601 : Int) * 500189795939 * 500189795939 := rfl
  have hBridge6 : (q11EdgeS001G018082P07LogY * q11EdgeS001G018082P07LogY) = N3.frac (2456790135320590166601) (250189831961498460891721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P07LogY ^ 2) = (q11EdgeS001G018082P07LogY * q11EdgeS001G018082P07LogY) := pow_two q11EdgeS001G018082P07LogY
  have hBridge8 : (q11EdgeS001G018082P07LogY ^ 2) = N3.frac (2456790135320590166601) (250189831961498460891721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P07LogH3 = N3.frac (693845514150120983059674720776371349339867012071) (4819811305303058433522912441409675971675448321757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P07LogH4 = N3.frac (2774199262794368381308340) (24768793364188347628280379) := rfl
  have hInt19 : (250189831961498460891721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24768793364188347628280379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (688544472186151204788987491629953710239349760251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2456790135320590166601 : Int) * (2774199262794368381308340 : Int) * (688544472186151204788987491629953710239349760251 : Int) = (757291709138539752955318449488234157216750260 : Int) * 250189831961498460891721 * 24768793364188347628280379 := rfl
  have hBridge23 : ((q11EdgeS001G018082P07LogY ^ 2) * q11EdgeS001G018082P07LogH4) = N3.frac (757291709138539752955318449488234157216750260) (688544472186151204788987491629953710239349760251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (688544472186151204788987491629953710239349760251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4819811305303058433522912441409675971675448321757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 688544472186151204788987491629953710239349760251 + (757291709138539752955318449488234157216750260 : Int) * 7) * (4819811305303058433522912441409675971675448321757 : Int) = (693845514150120983059674720776371349339867012071 : Int) * 7 * 688544472186151204788987491629953710239349760251 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G018082P07LogY ^ 2) * q11EdgeS001G018082P07LogH4)) = N3.frac (693845514150120983059674720776371349339867012071) (4819811305303058433522912441409675971675448321757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4819811305303058433522912441409675971675448321757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4819811305303058433522912441409675971675448321757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (693845514150120983059674720776371349339867012071 : Int) * 4819811305303058433522912441409675971675448321757 = (693845514150120983059674720776371349339867012071 : Int) * 4819811305303058433522912441409675971675448321757 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G018082P07LogY ^ 2) * q11EdgeS001G018082P07LogH4)) = q11EdgeS001G018082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P07LogY ^ 2) 3 2 q11EdgeS001G018082P07LogH4 q11EdgeS001G018082P07LogH3 q11EdgeS001G018082P07LogH4_exact hBridge32
theorem q11EdgeS001G018082P07LogH2_exact : hsum (q11EdgeS001G018082P07LogY ^ 2) 2 4 = q11EdgeS001G018082P07LogH2 := by
  have hBridge1 : q11EdgeS001G018082P07LogY = N3.frac (-49566017949) (500189795939) := rfl
  have hInt2 : (500189795939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500189795939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250189831961498460891721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49566017949 : Int) * (-49566017949 : Int) * (250189831961498460891721 : Int) = (2456790135320590166601 : Int) * 500189795939 * 500189795939 := rfl
  have hBridge6 : (q11EdgeS001G018082P07LogY * q11EdgeS001G018082P07LogY) = N3.frac (2456790135320590166601) (250189831961498460891721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P07LogY ^ 2) = (q11EdgeS001G018082P07LogY * q11EdgeS001G018082P07LogY) := pow_two q11EdgeS001G018082P07LogY
  have hBridge8 : (q11EdgeS001G018082P07LogY ^ 2) = N3.frac (2456790135320590166601) (250189831961498460891721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P07LogH2 = N3.frac (173484420661843578007100135176929124013719546988989664380874653855096736) (861334128971359103645449766030375349748549916786315929560244605103909855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P07LogH3 = N3.frac (693845514150120983059674720776371349339867012071) (4819811305303058433522912441409675971675448321757) := rfl
  have hInt19 : (250189831961498460891721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4819811305303058433522912441409675971675448321757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (172266825794271820729089953206075069949709983357263185912048921020781971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2456790135320590166601 : Int) * (693845514150120983059674720776371349339867012071 : Int) * (172266825794271820729089953206075069949709983357263185912048921020781971 : Int) = (243518973514351455602036394170810812801912726345295693765146566862953 : Int) * 250189831961498460891721 * 4819811305303058433522912441409675971675448321757 := rfl
  have hBridge23 : ((q11EdgeS001G018082P07LogY ^ 2) * q11EdgeS001G018082P07LogH3) = N3.frac (243518973514351455602036394170810812801912726345295693765146566862953) (172266825794271820729089953206075069949709983357263185912048921020781971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (172266825794271820729089953206075069949709983357263185912048921020781971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (861334128971359103645449766030375349748549916786315929560244605103909855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 172266825794271820729089953206075069949709983357263185912048921020781971 + (243518973514351455602036394170810812801912726345295693765146566862953 : Int) * 5) * (861334128971359103645449766030375349748549916786315929560244605103909855 : Int) = (173484420661843578007100135176929124013719546988989664380874653855096736 : Int) * 5 * 172266825794271820729089953206075069949709983357263185912048921020781971 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G018082P07LogY ^ 2) * q11EdgeS001G018082P07LogH3)) = N3.frac (173484420661843578007100135176929124013719546988989664380874653855096736) (861334128971359103645449766030375349748549916786315929560244605103909855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (861334128971359103645449766030375349748549916786315929560244605103909855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (861334128971359103645449766030375349748549916786315929560244605103909855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (173484420661843578007100135176929124013719546988989664380874653855096736 : Int) * 861334128971359103645449766030375349748549916786315929560244605103909855 = (173484420661843578007100135176929124013719546988989664380874653855096736 : Int) * 861334128971359103645449766030375349748549916786315929560244605103909855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G018082P07LogY ^ 2) * q11EdgeS001G018082P07LogH3)) = q11EdgeS001G018082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P07LogY ^ 2) 2 3 q11EdgeS001G018082P07LogH3 q11EdgeS001G018082P07LogH2 q11EdgeS001G018082P07LogH3_exact hBridge32
theorem q11EdgeS001G018082P07LogH1_exact : hsum (q11EdgeS001G018082P07LogY ^ 2) 1 5 = q11EdgeS001G018082P07LogH1 := by
  have hBridge1 : q11EdgeS001G018082P07LogY = N3.frac (-49566017949) (500189795939) := rfl
  have hInt2 : (500189795939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500189795939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250189831961498460891721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49566017949 : Int) * (-49566017949 : Int) * (250189831961498460891721 : Int) = (2456790135320590166601 : Int) * 500189795939 * 500189795939 := rfl
  have hBridge6 : (q11EdgeS001G018082P07LogY * q11EdgeS001G018082P07LogY) = N3.frac (2456790135320590166601) (250189831961498460891721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P07LogY ^ 2) = (q11EdgeS001G018082P07LogY * q11EdgeS001G018082P07LogY) := pow_two q11EdgeS001G018082P07LogY
  have hBridge8 : (q11EdgeS001G018082P07LogY ^ 2) = N3.frac (2456790135320590166601) (250189831961498460891721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P07LogH1 = N3.frac (216775685429989451918890268878929629297650996343931953306923450291900855299611859157708533753463) (646491122970143931902518361894036390782637756986190745016749293285589108347378550207560699431365) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P07LogH2 = N3.frac (173484420661843578007100135176929124013719546988989664380874653855096736) (861334128971359103645449766030375349748549916786315929560244605103909855) := rfl
  have hInt19 : (250189831961498460891721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (861334128971359103645449766030375349748549916786315929560244605103909855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (215497040990047977300839453964678796927545918995396915005583097761863036115792850069186899810455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2456790135320590166601 : Int) * (173484420661843578007100135176929124013719546988989664380874653855096736 : Int) * (215497040990047977300839453964678796927545918995396915005583097761863036115792850069186899810455 : Int) = (426214813313824872683604971416944123368359116178346100446784176679273061273003029507211314336 : Int) * 250189831961498460891721 * 861334128971359103645449766030375349748549916786315929560244605103909855 := rfl
  have hBridge23 : ((q11EdgeS001G018082P07LogY ^ 2) * q11EdgeS001G018082P07LogH2) = N3.frac (426214813313824872683604971416944123368359116178346100446784176679273061273003029507211314336) (215497040990047977300839453964678796927545918995396915005583097761863036115792850069186899810455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (215497040990047977300839453964678796927545918995396915005583097761863036115792850069186899810455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (646491122970143931902518361894036390782637756986190745016749293285589108347378550207560699431365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 215497040990047977300839453964678796927545918995396915005583097761863036115792850069186899810455 + (426214813313824872683604971416944123368359116178346100446784176679273061273003029507211314336 : Int) * 3) * (646491122970143931902518361894036390782637756986190745016749293285589108347378550207560699431365 : Int) = (216775685429989451918890268878929629297650996343931953306923450291900855299611859157708533753463 : Int) * 3 * 215497040990047977300839453964678796927545918995396915005583097761863036115792850069186899810455 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G018082P07LogY ^ 2) * q11EdgeS001G018082P07LogH2)) = N3.frac (216775685429989451918890268878929629297650996343931953306923450291900855299611859157708533753463) (646491122970143931902518361894036390782637756986190745016749293285589108347378550207560699431365) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (646491122970143931902518361894036390782637756986190745016749293285589108347378550207560699431365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (646491122970143931902518361894036390782637756986190745016749293285589108347378550207560699431365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (216775685429989451918890268878929629297650996343931953306923450291900855299611859157708533753463 : Int) * 646491122970143931902518361894036390782637756986190745016749293285589108347378550207560699431365 = (216775685429989451918890268878929629297650996343931953306923450291900855299611859157708533753463 : Int) * 646491122970143931902518361894036390782637756986190745016749293285589108347378550207560699431365 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G018082P07LogY ^ 2) * q11EdgeS001G018082P07LogH2)) = q11EdgeS001G018082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P07LogY ^ 2) 1 4 q11EdgeS001G018082P07LogH2 q11EdgeS001G018082P07LogH1 q11EdgeS001G018082P07LogH2_exact hBridge32
theorem q11EdgeS001G018082P07LogH0_exact : hsum (q11EdgeS001G018082P07LogY ^ 2) 0 6 = q11EdgeS001G018082P07LogH0 := by
  have hBridge1 : q11EdgeS001G018082P07LogY = N3.frac (-49566017949) (500189795939) := rfl
  have hInt2 : (500189795939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500189795939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250189831961498460891721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49566017949 : Int) * (-49566017949 : Int) * (250189831961498460891721 : Int) = (2456790135320590166601 : Int) * 500189795939 * 500189795939 := rfl
  have hBridge6 : (q11EdgeS001G018082P07LogY * q11EdgeS001G018082P07LogY) = N3.frac (2456790135320590166601) (250189831961498460891721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P07LogY ^ 2) = (q11EdgeS001G018082P07LogY * q11EdgeS001G018082P07LogY) := pow_two q11EdgeS001G018082P07LogY
  have hBridge8 : (q11EdgeS001G018082P07LogY ^ 2) = N3.frac (2456790135320590166601) (250189831961498460891721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P07LogH0 = N3.frac (54092692595347501852018579108261132744566318981472112176065782900171489874549425439446732451279624675196161596855639476) (53915168473500249361440101535113932233547449087523518111555254584610363596711431065383684219736682159577185885178743055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P07LogH1 = N3.frac (216775685429989451918890268878929629297650996343931953306923450291900855299611859157708533753463) (646491122970143931902518361894036390782637756986190745016749293285589108347378550207560699431365) := rfl
  have hInt19 : (250189831961498460891721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (646491122970143931902518361894036390782637756986190745016749293285589108347378550207560699431365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53915168473500249361440101535113932233547449087523518111555254584610363596711431065383684219736682159577185885178743055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2456790135320590166601 : Int) * (216775685429989451918890268878929629297650996343931953306923450291900855299611859157708533753463 : Int) * (53915168473500249361440101535113932233547449087523518111555254584610363596711431065383684219736682159577185885178743055 : Int) = (177524121847252490578477573147200511018869893948594064510528315561126277837994374063048231542942515618975711676896421 : Int) * 250189831961498460891721 * 646491122970143931902518361894036390782637756986190745016749293285589108347378550207560699431365 := rfl
  have hBridge23 : ((q11EdgeS001G018082P07LogY ^ 2) * q11EdgeS001G018082P07LogH1) = N3.frac (177524121847252490578477573147200511018869893948594064510528315561126277837994374063048231542942515618975711676896421) (53915168473500249361440101535113932233547449087523518111555254584610363596711431065383684219736682159577185885178743055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53915168473500249361440101535113932233547449087523518111555254584610363596711431065383684219736682159577185885178743055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (53915168473500249361440101535113932233547449087523518111555254584610363596711431065383684219736682159577185885178743055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53915168473500249361440101535113932233547449087523518111555254584610363596711431065383684219736682159577185885178743055 + (177524121847252490578477573147200511018869893948594064510528315561126277837994374063048231542942515618975711676896421 : Int) * 1) * (53915168473500249361440101535113932233547449087523518111555254584610363596711431065383684219736682159577185885178743055 : Int) = (54092692595347501852018579108261132744566318981472112176065782900171489874549425439446732451279624675196161596855639476 : Int) * 1 * 53915168473500249361440101535113932233547449087523518111555254584610363596711431065383684219736682159577185885178743055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G018082P07LogY ^ 2) * q11EdgeS001G018082P07LogH1)) = N3.frac (54092692595347501852018579108261132744566318981472112176065782900171489874549425439446732451279624675196161596855639476) (53915168473500249361440101535113932233547449087523518111555254584610363596711431065383684219736682159577185885178743055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53915168473500249361440101535113932233547449087523518111555254584610363596711431065383684219736682159577185885178743055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53915168473500249361440101535113932233547449087523518111555254584610363596711431065383684219736682159577185885178743055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54092692595347501852018579108261132744566318981472112176065782900171489874549425439446732451279624675196161596855639476 : Int) * 53915168473500249361440101535113932233547449087523518111555254584610363596711431065383684219736682159577185885178743055 = (54092692595347501852018579108261132744566318981472112176065782900171489874549425439446732451279624675196161596855639476 : Int) * 53915168473500249361440101535113932233547449087523518111555254584610363596711431065383684219736682159577185885178743055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G018082P07LogY ^ 2) * q11EdgeS001G018082P07LogH1)) = q11EdgeS001G018082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P07LogY ^ 2) 0 5 q11EdgeS001G018082P07LogH1 q11EdgeS001G018082P07LogH0 q11EdgeS001G018082P07LogH1_exact hBridge32
theorem q11EdgeS001G018082P07LogP0_exact : (q11EdgeS001G018082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G018082P07LogP0 := by
  have hBridge1 : q11EdgeS001G018082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G018082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G018082P07LogP1_exact : (q11EdgeS001G018082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G018082P07LogP1 := by
  have hBridge1 : q11EdgeS001G018082P07LogP1 = N3.frac (2456790135320590166601) (250189831961498460891721) := rfl
  have hBridge2 : q11EdgeS001G018082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G018082P07LogY = N3.frac (-49566017949) (500189795939) := rfl
  have hInt4 : (500189795939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500189795939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250189831961498460891721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49566017949 : Int) * (-49566017949 : Int) * (250189831961498460891721 : Int) = (2456790135320590166601 : Int) * 500189795939 * 500189795939 := rfl
  have hBridge8 : (q11EdgeS001G018082P07LogY * q11EdgeS001G018082P07LogY) = N3.frac (2456790135320590166601) (250189831961498460891721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P07LogY ^ 2) = (q11EdgeS001G018082P07LogY * q11EdgeS001G018082P07LogY) := pow_two q11EdgeS001G018082P07LogY
  have hBridge10 : (q11EdgeS001G018082P07LogY ^ 2) = N3.frac (2456790135320590166601) (250189831961498460891721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250189831961498460891721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (250189831961498460891721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2456790135320590166601 : Int) * (250189831961498460891721 : Int) = (2456790135320590166601 : Int) * 1 * 250189831961498460891721 := rfl
  have hBridge15 : (q11EdgeS001G018082P07LogP0 * (q11EdgeS001G018082P07LogY ^ 2)) = N3.frac (2456790135320590166601) (250189831961498460891721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (250189831961498460891721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (250189831961498460891721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2456790135320590166601 : Int) * 250189831961498460891721 = (2456790135320590166601 : Int) * 250189831961498460891721 := rfl
  have hBridge19 : (q11EdgeS001G018082P07LogP0 * (q11EdgeS001G018082P07LogY ^ 2)) = q11EdgeS001G018082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P07LogY ^ 2) 0 q11EdgeS001G018082P07LogP0 q11EdgeS001G018082P07LogP1 q11EdgeS001G018082P07LogP0_exact hBridge19
theorem q11EdgeS001G018082P07LogP2_exact : (q11EdgeS001G018082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G018082P07LogP2 := by
  have hBridge1 : q11EdgeS001G018082P07LogP2 = N3.frac (6035817769008563742469464617191256935893201) (62594952016922836798998862875450337294486341841) := rfl
  have hBridge2 : q11EdgeS001G018082P07LogP1 = N3.frac (2456790135320590166601) (250189831961498460891721) := rfl
  have hBridge3 : q11EdgeS001G018082P07LogY = N3.frac (-49566017949) (500189795939) := rfl
  have hInt4 : (500189795939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500189795939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250189831961498460891721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49566017949 : Int) * (-49566017949 : Int) * (250189831961498460891721 : Int) = (2456790135320590166601 : Int) * 500189795939 * 500189795939 := rfl
  have hBridge8 : (q11EdgeS001G018082P07LogY * q11EdgeS001G018082P07LogY) = N3.frac (2456790135320590166601) (250189831961498460891721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P07LogY ^ 2) = (q11EdgeS001G018082P07LogY * q11EdgeS001G018082P07LogY) := pow_two q11EdgeS001G018082P07LogY
  have hBridge10 : (q11EdgeS001G018082P07LogY ^ 2) = N3.frac (2456790135320590166601) (250189831961498460891721) := hBridge9.trans hBridge8
  have hInt11 : (250189831961498460891721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250189831961498460891721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (62594952016922836798998862875450337294486341841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2456790135320590166601 : Int) * (2456790135320590166601 : Int) * (62594952016922836798998862875450337294486341841 : Int) = (6035817769008563742469464617191256935893201 : Int) * 250189831961498460891721 * 250189831961498460891721 := rfl
  have hBridge15 : (q11EdgeS001G018082P07LogP1 * (q11EdgeS001G018082P07LogY ^ 2)) = N3.frac (6035817769008563742469464617191256935893201) (62594952016922836798998862875450337294486341841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62594952016922836798998862875450337294486341841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (62594952016922836798998862875450337294486341841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6035817769008563742469464617191256935893201 : Int) * 62594952016922836798998862875450337294486341841 = (6035817769008563742469464617191256935893201 : Int) * 62594952016922836798998862875450337294486341841 := rfl
  have hBridge19 : (q11EdgeS001G018082P07LogP1 * (q11EdgeS001G018082P07LogY ^ 2)) = q11EdgeS001G018082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P07LogY ^ 2) 1 q11EdgeS001G018082P07LogP1 q11EdgeS001G018082P07LogP2 q11EdgeS001G018082P07LogP1_exact hBridge19
theorem q11EdgeS001G018082P07LogP3_exact : (q11EdgeS001G018082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G018082P07LogP3 := by
  have hBridge1 : q11EdgeS001G018082P07LogP3 = N3.frac (14828737553492971957157392795041045169133363380130733085333179801) (15660620526751983702644541200552279086337271214296653264731720092798361) := rfl
  have hBridge2 : q11EdgeS001G018082P07LogP2 = N3.frac (6035817769008563742469464617191256935893201) (62594952016922836798998862875450337294486341841) := rfl
  have hBridge3 : q11EdgeS001G018082P07LogY = N3.frac (-49566017949) (500189795939) := rfl
  have hInt4 : (500189795939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500189795939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250189831961498460891721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49566017949 : Int) * (-49566017949 : Int) * (250189831961498460891721 : Int) = (2456790135320590166601 : Int) * 500189795939 * 500189795939 := rfl
  have hBridge8 : (q11EdgeS001G018082P07LogY * q11EdgeS001G018082P07LogY) = N3.frac (2456790135320590166601) (250189831961498460891721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P07LogY ^ 2) = (q11EdgeS001G018082P07LogY * q11EdgeS001G018082P07LogY) := pow_two q11EdgeS001G018082P07LogY
  have hBridge10 : (q11EdgeS001G018082P07LogY ^ 2) = N3.frac (2456790135320590166601) (250189831961498460891721) := hBridge9.trans hBridge8
  have hInt11 : (62594952016922836798998862875450337294486341841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250189831961498460891721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15660620526751983702644541200552279086337271214296653264731720092798361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6035817769008563742469464617191256935893201 : Int) * (2456790135320590166601 : Int) * (15660620526751983702644541200552279086337271214296653264731720092798361 : Int) = (14828737553492971957157392795041045169133363380130733085333179801 : Int) * 62594952016922836798998862875450337294486341841 * 250189831961498460891721 := rfl
  have hBridge15 : (q11EdgeS001G018082P07LogP2 * (q11EdgeS001G018082P07LogY ^ 2)) = N3.frac (14828737553492971957157392795041045169133363380130733085333179801) (15660620526751983702644541200552279086337271214296653264731720092798361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15660620526751983702644541200552279086337271214296653264731720092798361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15660620526751983702644541200552279086337271214296653264731720092798361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14828737553492971957157392795041045169133363380130733085333179801 : Int) * 15660620526751983702644541200552279086337271214296653264731720092798361 = (14828737553492971957157392795041045169133363380130733085333179801 : Int) * 15660620526751983702644541200552279086337271214296653264731720092798361 := rfl
  have hBridge19 : (q11EdgeS001G018082P07LogP2 * (q11EdgeS001G018082P07LogY ^ 2)) = q11EdgeS001G018082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P07LogY ^ 2) 2 q11EdgeS001G018082P07LogP2 q11EdgeS001G018082P07LogP3 q11EdgeS001G018082P07LogP2_exact hBridge19
theorem q11EdgeS001G018082P07LogP4_exact : (q11EdgeS001G018082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G018082P07LogP4 := by
  have hBridge1 : q11EdgeS001G018082P07LogP4 = N3.frac (36431096140679515738932742290404626282157259369081071243188253536265289996995678026401) (3918128018000872314560717344812341762319016709007216636465147232033873383923506364894307269281) := rfl
  have hBridge2 : q11EdgeS001G018082P07LogP3 = N3.frac (14828737553492971957157392795041045169133363380130733085333179801) (15660620526751983702644541200552279086337271214296653264731720092798361) := rfl
  have hBridge3 : q11EdgeS001G018082P07LogY = N3.frac (-49566017949) (500189795939) := rfl
  have hInt4 : (500189795939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500189795939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250189831961498460891721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49566017949 : Int) * (-49566017949 : Int) * (250189831961498460891721 : Int) = (2456790135320590166601 : Int) * 500189795939 * 500189795939 := rfl
  have hBridge8 : (q11EdgeS001G018082P07LogY * q11EdgeS001G018082P07LogY) = N3.frac (2456790135320590166601) (250189831961498460891721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P07LogY ^ 2) = (q11EdgeS001G018082P07LogY * q11EdgeS001G018082P07LogY) := pow_two q11EdgeS001G018082P07LogY
  have hBridge10 : (q11EdgeS001G018082P07LogY ^ 2) = N3.frac (2456790135320590166601) (250189831961498460891721) := hBridge9.trans hBridge8
  have hInt11 : (15660620526751983702644541200552279086337271214296653264731720092798361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250189831961498460891721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3918128018000872314560717344812341762319016709007216636465147232033873383923506364894307269281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14828737553492971957157392795041045169133363380130733085333179801 : Int) * (2456790135320590166601 : Int) * (3918128018000872314560717344812341762319016709007216636465147232033873383923506364894307269281 : Int) = (36431096140679515738932742290404626282157259369081071243188253536265289996995678026401 : Int) * 15660620526751983702644541200552279086337271214296653264731720092798361 * 250189831961498460891721 := rfl
  have hBridge15 : (q11EdgeS001G018082P07LogP3 * (q11EdgeS001G018082P07LogY ^ 2)) = N3.frac (36431096140679515738932742290404626282157259369081071243188253536265289996995678026401) (3918128018000872314560717344812341762319016709007216636465147232033873383923506364894307269281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3918128018000872314560717344812341762319016709007216636465147232033873383923506364894307269281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3918128018000872314560717344812341762319016709007216636465147232033873383923506364894307269281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36431096140679515738932742290404626282157259369081071243188253536265289996995678026401 : Int) * 3918128018000872314560717344812341762319016709007216636465147232033873383923506364894307269281 = (36431096140679515738932742290404626282157259369081071243188253536265289996995678026401 : Int) * 3918128018000872314560717344812341762319016709007216636465147232033873383923506364894307269281 := rfl
  have hBridge19 : (q11EdgeS001G018082P07LogP3 * (q11EdgeS001G018082P07LogY ^ 2)) = q11EdgeS001G018082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P07LogY ^ 2) 3 q11EdgeS001G018082P07LogP3 q11EdgeS001G018082P07LogP4 q11EdgeS001G018082P07LogP3_exact hBridge19
theorem q11EdgeS001G018082P07LogP5_exact : (q11EdgeS001G018082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G018082P07LogP5 := by
  have hBridge1 : q11EdgeS001G018082P07LogP5 = N3.frac (89503557617337457645184690771655840481180298800092638860312356013904701595130678128368669562095851466433001) (980275790427277261117092755183889676973589983409518511119186446992915701758389655734248803995212402901403379730522601) := rfl
  have hBridge2 : q11EdgeS001G018082P07LogP4 = N3.frac (36431096140679515738932742290404626282157259369081071243188253536265289996995678026401) (3918128018000872314560717344812341762319016709007216636465147232033873383923506364894307269281) := rfl
  have hBridge3 : q11EdgeS001G018082P07LogY = N3.frac (-49566017949) (500189795939) := rfl
  have hInt4 : (500189795939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500189795939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250189831961498460891721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49566017949 : Int) * (-49566017949 : Int) * (250189831961498460891721 : Int) = (2456790135320590166601 : Int) * 500189795939 * 500189795939 := rfl
  have hBridge8 : (q11EdgeS001G018082P07LogY * q11EdgeS001G018082P07LogY) = N3.frac (2456790135320590166601) (250189831961498460891721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P07LogY ^ 2) = (q11EdgeS001G018082P07LogY * q11EdgeS001G018082P07LogY) := pow_two q11EdgeS001G018082P07LogY
  have hBridge10 : (q11EdgeS001G018082P07LogY ^ 2) = N3.frac (2456790135320590166601) (250189831961498460891721) := hBridge9.trans hBridge8
  have hInt11 : (3918128018000872314560717344812341762319016709007216636465147232033873383923506364894307269281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250189831961498460891721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (980275790427277261117092755183889676973589983409518511119186446992915701758389655734248803995212402901403379730522601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36431096140679515738932742290404626282157259369081071243188253536265289996995678026401 : Int) * (2456790135320590166601 : Int) * (980275790427277261117092755183889676973589983409518511119186446992915701758389655734248803995212402901403379730522601 : Int) = (89503557617337457645184690771655840481180298800092638860312356013904701595130678128368669562095851466433001 : Int) * 3918128018000872314560717344812341762319016709007216636465147232033873383923506364894307269281 * 250189831961498460891721 := rfl
  have hBridge15 : (q11EdgeS001G018082P07LogP4 * (q11EdgeS001G018082P07LogY ^ 2)) = N3.frac (89503557617337457645184690771655840481180298800092638860312356013904701595130678128368669562095851466433001) (980275790427277261117092755183889676973589983409518511119186446992915701758389655734248803995212402901403379730522601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (980275790427277261117092755183889676973589983409518511119186446992915701758389655734248803995212402901403379730522601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (980275790427277261117092755183889676973589983409518511119186446992915701758389655734248803995212402901403379730522601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89503557617337457645184690771655840481180298800092638860312356013904701595130678128368669562095851466433001 : Int) * 980275790427277261117092755183889676973589983409518511119186446992915701758389655734248803995212402901403379730522601 = (89503557617337457645184690771655840481180298800092638860312356013904701595130678128368669562095851466433001 : Int) * 980275790427277261117092755183889676973589983409518511119186446992915701758389655734248803995212402901403379730522601 := rfl
  have hBridge19 : (q11EdgeS001G018082P07LogP4 * (q11EdgeS001G018082P07LogY ^ 2)) = q11EdgeS001G018082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P07LogY ^ 2) 4 q11EdgeS001G018082P07LogP4 q11EdgeS001G018082P07LogP5 q11EdgeS001G018082P07LogP4_exact hBridge19
theorem q11EdgeS001G018082P07LogP6_exact : (q11EdgeS001G018082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G018082P07LogP6 := by
  have hBridge1 : q11EdgeS001G018082P07LogP6 = N3.frac (219891457430372731356594496693337147669197224396916204235573698760030258690432346618556545574771676446418907231599840949794399601) (245255035282925579494270644303486402551729079377857756448525109409157939110450046649780617739617692390244671747621955663205450033375804286321) := rfl
  have hBridge2 : q11EdgeS001G018082P07LogP5 = N3.frac (89503557617337457645184690771655840481180298800092638860312356013904701595130678128368669562095851466433001) (980275790427277261117092755183889676973589983409518511119186446992915701758389655734248803995212402901403379730522601) := rfl
  have hBridge3 : q11EdgeS001G018082P07LogY = N3.frac (-49566017949) (500189795939) := rfl
  have hInt4 : (500189795939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500189795939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250189831961498460891721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49566017949 : Int) * (-49566017949 : Int) * (250189831961498460891721 : Int) = (2456790135320590166601 : Int) * 500189795939 * 500189795939 := rfl
  have hBridge8 : (q11EdgeS001G018082P07LogY * q11EdgeS001G018082P07LogY) = N3.frac (2456790135320590166601) (250189831961498460891721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P07LogY ^ 2) = (q11EdgeS001G018082P07LogY * q11EdgeS001G018082P07LogY) := pow_two q11EdgeS001G018082P07LogY
  have hBridge10 : (q11EdgeS001G018082P07LogY ^ 2) = N3.frac (2456790135320590166601) (250189831961498460891721) := hBridge9.trans hBridge8
  have hInt11 : (980275790427277261117092755183889676973589983409518511119186446992915701758389655734248803995212402901403379730522601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250189831961498460891721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (245255035282925579494270644303486402551729079377857756448525109409157939110450046649780617739617692390244671747621955663205450033375804286321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89503557617337457645184690771655840481180298800092638860312356013904701595130678128368669562095851466433001 : Int) * (2456790135320590166601 : Int) * (245255035282925579494270644303486402551729079377857756448525109409157939110450046649780617739617692390244671747621955663205450033375804286321 : Int) = (219891457430372731356594496693337147669197224396916204235573698760030258690432346618556545574771676446418907231599840949794399601 : Int) * 980275790427277261117092755183889676973589983409518511119186446992915701758389655734248803995212402901403379730522601 * 250189831961498460891721 := rfl
  have hBridge15 : (q11EdgeS001G018082P07LogP5 * (q11EdgeS001G018082P07LogY ^ 2)) = N3.frac (219891457430372731356594496693337147669197224396916204235573698760030258690432346618556545574771676446418907231599840949794399601) (245255035282925579494270644303486402551729079377857756448525109409157939110450046649780617739617692390244671747621955663205450033375804286321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (245255035282925579494270644303486402551729079377857756448525109409157939110450046649780617739617692390244671747621955663205450033375804286321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (245255035282925579494270644303486402551729079377857756448525109409157939110450046649780617739617692390244671747621955663205450033375804286321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (219891457430372731356594496693337147669197224396916204235573698760030258690432346618556545574771676446418907231599840949794399601 : Int) * 245255035282925579494270644303486402551729079377857756448525109409157939110450046649780617739617692390244671747621955663205450033375804286321 = (219891457430372731356594496693337147669197224396916204235573698760030258690432346618556545574771676446418907231599840949794399601 : Int) * 245255035282925579494270644303486402551729079377857756448525109409157939110450046649780617739617692390244671747621955663205450033375804286321 := rfl
  have hBridge19 : (q11EdgeS001G018082P07LogP5 * (q11EdgeS001G018082P07LogY ^ 2)) = q11EdgeS001G018082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P07LogY ^ 2) 5 q11EdgeS001G018082P07LogP5 q11EdgeS001G018082P07LogP6 q11EdgeS001G018082P07LogP5_exact hBridge19
def q11EdgeS001G018082P07LogPositive : QI := ⟨((4246054249 : Rat) / 8589934592), ((543494943875 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G018082P07LogPositive_exact : logPos q11EdgeS001G018082P07LogArgument q11EdgeS001G018082P07LogK = q11EdgeS001G018082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G018082P07LogArgument q11EdgeS001G018082P07LogK q11EdgeS001G018082P07LogDown q11EdgeS001G018082P07LogUp q11EdgeS001G018082P07LogY q11EdgeS001G018082P07LogH0 q11EdgeS001G018082P07LogP6 q11EdgeS001G018082P07LogPositive
    q11EdgeS001G018082P07LogDown_exact q11EdgeS001G018082P07LogUp_exact q11EdgeS001G018082P07LogY_exact q11EdgeS001G018082P07LogH0_exact q11EdgeS001G018082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P07LogDown = N3.frac (225311888995) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G018082P07LogUp = N3.frac (901247555981) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G018082P07LogY = N3.frac (-49566017949) (500189795939) := rfl
  have hBridge7 : q11EdgeS001G018082P07LogH0 = N3.frac (54092692595347501852018579108261132744566318981472112176065782900171489874549425439446732451279624675196161596855639476) (53915168473500249361440101535113932233547449087523518111555254584610363596711431065383684219736682159577185885178743055) := rfl
  have hBridge8 : q11EdgeS001G018082P07LogP6 = N3.frac (219891457430372731356594496693337147669197224396916204235573698760030258690432346618556545574771676446418907231599840949794399601) (245255035282925579494270644303486402551729079377857756448525109409157939110450046649780617739617692390244671747621955663205450033375804286321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (225311888995 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 225311888994 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G018082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (500189795939 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 500189795938 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-49566017949 : Int) * 1 < (0 : Int) * 500189795939 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49566017948 rfl
  have hBridge16 : q11EdgeS001G018082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G018082P07LogY) = N3.frac (49566017949) (500189795939) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-49566017949) (500189795939))
  have hInt18 : (500189795939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (53915168473500249361440101535113932233547449087523518111555254584610363596711431065383684219736682159577185885178743055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26967817116776895857164339442020078407013973049162380275082193428599451977263684796062930376610105485711814442427426573220963453645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-49566017949 : Int) * (54092692595347501852018579108261132744566318981472112176065782900171489874549425439446732451279624675196161596855639476 : Int) * (26967817116776895857164339442020078407013973049162380275082193428599451977263684796062930376610105485711814442427426573220963453645 : Int) = (-2681159372090733670689463633961547719796245798856506110561818043434637342299988579619253953309526644668756240805651128229288954724 : Int) * 500189795939 * 53915168473500249361440101535113932233547449087523518111555254584610363596711431065383684219736682159577185885178743055 := rfl
  have hBridge22 : (q11EdgeS001G018082P07LogY * q11EdgeS001G018082P07LogH0) = N3.frac (-2681159372090733670689463633961547719796245798856506110561818043434637342299988579619253953309526644668756240805651128229288954724) (26967817116776895857164339442020078407013973049162380275082193428599451977263684796062930376610105485711814442427426573220963453645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26967817116776895857164339442020078407013973049162380275082193428599451977263684796062930376610105485711814442427426573220963453645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26967817116776895857164339442020078407013973049162380275082193428599451977263684796062930376610105485711814442427426573220963453645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2681159372090733670689463633961547719796245798856506110561818043434637342299988579619253953309526644668756240805651128229288954724 : Int) * (26967817116776895857164339442020078407013973049162380275082193428599451977263684796062930376610105485711814442427426573220963453645 : Int) = (-5362318744181467341378927267923095439592491597713012221123636086869274684599977159238507906619053289337512481611302256458577909448 : Int) * 1 * 26967817116776895857164339442020078407013973049162380275082193428599451977263684796062930376610105485711814442427426573220963453645 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G018082P07LogY * q11EdgeS001G018082P07LogH0)) = N3.frac (-5362318744181467341378927267923095439592491597713012221123636086869274684599977159238507906619053289337512481611302256458577909448) (26967817116776895857164339442020078407013973049162380275082193428599451977263684796062930376610105485711814442427426573220963453645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (500189795939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (245255035282925579494270644303486402551729079377857756448525109409157939110450046649780617739617692390244671747621955663205450033375804286321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (122674066051178790738162556393798916478610577105623004272956135832884358421477796016206797786296736992550555515725064511694839462826904285274902519050419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49566017949 : Int) * (219891457430372731356594496693337147669197224396916204235573698760030258690432346618556545574771676446418907231599840949794399601 : Int) * (122674066051178790738162556393798916478610577105623004272956135832884358421477796016206797786296736992550555515725064511694839462826904285274902519050419 : Int) = (10899143925825624220181117942616570210079893138878529279389395777051978846033082927065563194430569436320020092614443616503054418482844438349 : Int) * 500189795939 * 245255035282925579494270644303486402551729079377857756448525109409157939110450046649780617739617692390244671747621955663205450033375804286321 := rfl
  have hBridge32 : ((-q11EdgeS001G018082P07LogY) * q11EdgeS001G018082P07LogP6) = N3.frac (10899143925825624220181117942616570210079893138878529279389395777051978846033082927065563194430569436320020092614443616503054418482844438349) (122674066051178790738162556393798916478610577105623004272956135832884358421477796016206797786296736992550555515725064511694839462826904285274902519050419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (500189795939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (500189795939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (250189831961498460891721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-49566017949 : Int) * (-49566017949 : Int) * (250189831961498460891721 : Int) = (2456790135320590166601 : Int) * 500189795939 * 500189795939 := rfl
  have hBridge37 : (q11EdgeS001G018082P07LogY * q11EdgeS001G018082P07LogY) = N3.frac (2456790135320590166601) (250189831961498460891721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G018082P07LogY ^ 2) = (q11EdgeS001G018082P07LogY * q11EdgeS001G018082P07LogY) := pow_two q11EdgeS001G018082P07LogY
  have hBridge39 : (q11EdgeS001G018082P07LogY ^ 2) = N3.frac (2456790135320590166601) (250189831961498460891721) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (250189831961498460891721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (250189831961498460891721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 250189831961498460891721 - (2456790135320590166601 : Int) * 1) * (250189831961498460891721 : Int) = (247733041826177870725120 : Int) * 1 * 250189831961498460891721 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G018082P07LogY ^ 2)) = N3.frac (247733041826177870725120) (250189831961498460891721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (122674066051178790738162556393798916478610577105623004272956135832884358421477796016206797786296736992550555515725064511694839462826904285274902519050419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (250189831961498460891721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (121469443013658295506887346889618147835275453903607918851506928367694626110852507456057613099727200493333757941790687026682149921080155758168270102855680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (247733041826177870725120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (10899143925825624220181117942616570210079893138878529279389395777051978846033082927065563194430569436320020092614443616503054418482844438349 : Int) * 250189831961498460891721 * (121469443013658295506887346889618147835275453903607918851506928367694626110852507456057613099727200493333757941790687026682149921080155758168270102855680 : Int) = (10899143925825624220181117942616570210079893138878529279389395777051978846033082927065563194430569436320020092614443616503054418482844438349 : Int) * 122674066051178790738162556393798916478610577105623004272956135832884358421477796016206797786296736992550555515725064511694839462826904285274902519050419 * (247733041826177870725120 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G018082P07LogY) * q11EdgeS001G018082P07LogP6) / ((1 : Rat) - (q11EdgeS001G018082P07LogY ^ 2))) = N3.frac (10899143925825624220181117942616570210079893138878529279389395777051978846033082927065563194430569436320020092614443616503054418482844438349) (121469443013658295506887346889618147835275453903607918851506928367694626110852507456057613099727200493333757941790687026682149921080155758168270102855680) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (121469443013658295506887346889618147835275453903607918851506928367694626110852507456057613099727200493333757941790687026682149921080155758168270102855680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (60734721506829147753443673444809073917637726951803959425753464183847313055426253728028806549863600246666878970895343513341074960540077879084135051427840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (10899143925825624220181117942616570210079893138878529279389395777051978846033082927065563194430569436320020092614443616503054418482844438349 : Int) * (60734721506829147753443673444809073917637726951803959425753464183847313055426253728028806549863600246666878970895343513341074960540077879084135051427840 : Int) = (10899143925825624220181117942616570210079893138878529279389395777051978846033082927065563194430569436320020092614443616503054418482844438349 : Int) * 1 * 121469443013658295506887346889618147835275453903607918851506928367694626110852507456057613099727200493333757941790687026682149921080155758168270102855680 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G018082P07LogY) * q11EdgeS001G018082P07LogP6) / ((1 : Rat) - (q11EdgeS001G018082P07LogY ^ 2)))) = N3.frac (10899143925825624220181117942616570210079893138878529279389395777051978846033082927065563194430569436320020092614443616503054418482844438349) (60734721506829147753443673444809073917637726951803959425753464183847313055426253728028806549863600246666878970895343513341074960540077879084135051427840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G018082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G018082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G018082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G018082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((901247555981 : Int) * 274877906944 - (225311888995 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G018082P07LogUp - q11EdgeS001G018082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (901247555980 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (225311888995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (901247555980 : Int) = (1 : Int) * 1099511627776 * (225311888995 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G018082P07LogUp - q11EdgeS001G018082P07LogDown) / q11EdgeS001G018082P07LogDown) = N3.frac (1) (901247555980) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (26967817116776895857164339442020078407013973049162380275082193428599451977263684796062930376610105485711814442427426573220963453645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (60734721506829147753443673444809073917637726951803959425753464183847313055426253728028806549863600246666878970895343513341074960540077879084135051427840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (133616387315024125057576081578579962618802999293968710736657621204464088721937758201663374409699920542667133735969755729350364913188171333985097113141248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-5362318744181467341378927267923095439592491597713012221123636086869274684599977159238507906619053289337512481611302256458577909448 : Int) * 60734721506829147753443673444809073917637726951803959425753464183847313055426253728028806549863600246666878970895343513341074960540077879084135051427840 - (10899143925825624220181117942616570210079893138878529279389395777051978846033082927065563194430569436320020092614443616503054418482844438349 : Int) * 26967817116776895857164339442020078407013973049162380275082193428599451977263684796062930376610105485711814442427426573220963453645) * (133616387315024125057576081578579962618802999293968710736657621204464088721937758201663374409699920542667133735969755729350364913188171333985097113141248 : Int) = (-26568470674776078967421435068410014040709552431942705848062805169275050226034145090802796757934320676714748126639747689865798033478402800281572846943043 : Int) * 26967817116776895857164339442020078407013973049162380275082193428599451977263684796062930376610105485711814442427426573220963453645 * 60734721506829147753443673444809073917637726951803959425753464183847313055426253728028806549863600246666878970895343513341074960540077879084135051427840 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G018082P07LogY * q11EdgeS001G018082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082P07LogY) * q11EdgeS001G018082P07LogP6) / ((1 : Rat) - (q11EdgeS001G018082P07LogY ^ 2))))) = N3.frac (-26568470674776078967421435068410014040709552431942705848062805169275050226034145090802796757934320676714748126639747689865798033478402800281572846943043) (133616387315024125057576081578579962618802999293968710736657621204464088721937758201663374409699920542667133735969755729350364913188171333985097113141248) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G018082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (133616387315024125057576081578579962618802999293968710736657621204464088721937758201663374409699920542667133735969755729350364913188171333985097113141248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (63713258416664183167255440511026364621545314452156405800179300882560772286385420895415961460924110671361510150895002236056501823991857211105869824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-26568470674776078967421435068410014040709552431942705848062805169275050226034145090802796757934320676714748126639747689865798033478402800281572846943043 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 133616387315024125057576081578579962618802999293968710736657621204464088721937758201663374409699920542667133735969755729350364913188171333985097113141248) * (63713258416664183167255440511026364621545314452156405800179300882560772286385420895415961460924110671361510150895002236056501823991857211105869824000000000000000000000 : Int) = (31493831381434695380448179755886448570516372905862634691770596441965941425596065770755968387355361729419129865414913086627175661322556285354636345200371190817503723233 : Int) * 133616387315024125057576081578579962618802999293968710736657621204464088721937758201663374409699920542667133735969755729350364913188171333985097113141248 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G018082P07LogY * q11EdgeS001G018082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082P07LogY) * q11EdgeS001G018082P07LogP6) / ((1 : Rat) - (q11EdgeS001G018082P07LogY ^ 2))))) + ((q11EdgeS001G018082P07LogK : Rat) * L2.lo)) = N3.frac (31493831381434695380448179755886448570516372905862634691770596441965941425596065770755968387355361729419129865414913086627175661322556285354636345200371190817503723233) (63713258416664183167255440511026364621545314452156405800179300882560772286385420895415961460924110671361510150895002236056501823991857211105869824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (26967817116776895857164339442020078407013973049162380275082193428599451977263684796062930376610105485711814442427426573220963453645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (60734721506829147753443673444809073917637726951803959425753464183847313055426253728028806549863600246666878970895343513341074960540077879084135051427840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (668081936575120625287880407892899813094014996469843553683288106022320443609688791008316872048499602713335668679848778646751824565940856669925485565706240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-5362318744181467341378927267923095439592491597713012221123636086869274684599977159238507906619053289337512481611302256458577909448 : Int) * 60734721506829147753443673444809073917637726951803959425753464183847313055426253728028806549863600246666878970895343513341074960540077879084135051427840 + (10899143925825624220181117942616570210079893138878529279389395777051978846033082927065563194430569436320020092614443616503054418482844438349 : Int) * 26967817116776895857164339442020078407013973049162380275082193428599451977263684796062930376610105485711814442427426573220963453645) * (668081936575120625287880407892899813094014996469843553683288106022320443609688791008316872048499602713335668679848778646751824565940856669925485565706240 : Int) = (-132842353373640613670739011609206085608810197615091771591258698202228684423075581919401255965276160993296268105599698007291472407828946804201241657071537 : Int) * 26967817116776895857164339442020078407013973049162380275082193428599451977263684796062930376610105485711814442427426573220963453645 * 60734721506829147753443673444809073917637726951803959425753464183847313055426253728028806549863600246666878970895343513341074960540077879084135051427840 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G018082P07LogY * q11EdgeS001G018082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082P07LogY) * q11EdgeS001G018082P07LogP6) / ((1 : Rat) - (q11EdgeS001G018082P07LogY ^ 2))))) = N3.frac (-132842353373640613670739011609206085608810197615091771591258698202228684423075581919401255965276160993296268105599698007291472407828946804201241657071537) (668081936575120625287880407892899813094014996469843553683288106022320443609688791008316872048499602713335668679848778646751824565940856669925485565706240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (668081936575120625287880407892899813094014996469843553683288106022320443609688791008316872048499602713335668679848778646751824565940856669925485565706240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (901247555980 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (668081936575120625287880407892899813094014996469843553683288106022320443609688791008316872048499602713335668679848778646751824565940856669925485565706240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-132842353373640613670739011609206085608810197615091771591258698202228684423075581919401255965276160993296268105599698007291472407828946804201241657071537 : Int) * 901247555980 + (1 : Int) * 668081936575120625287880407892899813094014996469843553683288106022320443609688791008316872048499602713335668679848778646751824565940856669925485565706240) * (668081936575120625287880407892899813094014996469843553683288106022320443609688791008316872048499602713335668679848778646751824565940856669925485565706240 : Int) = (-132842353372899327958348190613142605767524315215517494527187160131988725994353785072515687569963887613933289760612546402100776267122224324745136140310449 : Int) * 668081936575120625287880407892899813094014996469843553683288106022320443609688791008316872048499602713335668679848778646751824565940856669925485565706240 * 901247555980 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G018082P07LogY * q11EdgeS001G018082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082P07LogY) * q11EdgeS001G018082P07LogP6) / ((1 : Rat) - (q11EdgeS001G018082P07LogY ^ 2))))) + ((q11EdgeS001G018082P07LogUp - q11EdgeS001G018082P07LogDown) / q11EdgeS001G018082P07LogDown)) = N3.frac (-132842353372899327958348190613142605767524315215517494527187160131988725994353785072515687569963887613933289760612546402100776267122224324745136140310449) (668081936575120625287880407892899813094014996469843553683288106022320443609688791008316872048499602713335668679848778646751824565940856669925485565706240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G018082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (668081936575120625287880407892899813094014996469843553683288106022320443609688791008316872048499602713335668679848778646751824565940856669925485565706240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (63713258416664183167255440511026364621545314452156405800179300882560772286385420895415961460924110671361510150895002236056501823991857211105869824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-132842353372899327958348190613142605767524315215517494527187160131988725994353785072515687569963887613933289760612546402100776267122224324745136140310449 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 668081936575120625287880407892899813094014996469843553683288106022320443609688791008316872048499602713335668679848778646751824565940856669925485565706240) * (63713258416664183167255440511026364621545314452156405800179300882560772286385420895415961460924110671361510150895002236056501823991857211105869824000000000000000000000 : Int) = (31493831381528257209006821825272223665627392741533957945995457654778018822894900427234909032889629589893598835202004499165851882116245865824671890451331241082808811807 : Int) * 668081936575120625287880407892899813094014996469843553683288106022320443609688791008316872048499602713335668679848778646751824565940856669925485565706240 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G018082P07LogY * q11EdgeS001G018082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082P07LogY) * q11EdgeS001G018082P07LogP6) / ((1 : Rat) - (q11EdgeS001G018082P07LogY ^ 2))))) + ((q11EdgeS001G018082P07LogUp - q11EdgeS001G018082P07LogDown) / q11EdgeS001G018082P07LogDown)) + ((q11EdgeS001G018082P07LogK : Rat) * L2.hi)) = N3.frac (31493831381528257209006821825272223665627392741533957945995457654778018822894900427234909032889629589893598835202004499165851882116245865824671890451331241082808811807) (63713258416664183167255440511026364621545314452156405800179300882560772286385420895415961460924110671361510150895002236056501823991857211105869824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (63713258416664183167255440511026364621545314452156405800179300882560772286385420895415961460924110671361510150895002236056501823991857211105869824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (543494943872 : Int) * 63713258416664183167255440511026364621545314452156405800179300882560772286385420895415961460924110671361510150895002236056501823991857211105869824000000000000000000000 ≤ (31493831381434695380448179755886448570516372905862634691770596441965941425596065770755968387355361729419129865414913086627175661322556285354636345200371190817503723233 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37000844039062898984050348489188294505112483671032144776799176991382827352256903350426820291781747994049402652167455567133088360632982295173054367169022884856419319808 rfl
  have hInt115 : (31493831381434695380448179755886448570516372905862634691770596441965941425596065770755968387355361729419129865414913086627175661322556285354636345200371190817503723233 : Int) * 1099511627776 < ((543494943872 : Int)+1) * 63713258416664183167255440511026364621545314452156405800179300882560772286385420895415961460924110671361510150895002236056501823991857211105869824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26712414377601284183205092021838070116432830781124261023380123891177944934128517544989141169142362677312107498727546668923413463358874915932815456830977115143580680191 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G018082P07LogY * q11EdgeS001G018082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082P07LogY) * q11EdgeS001G018082P07LogP6) / ((1 : Rat) - (q11EdgeS001G018082P07LogY ^ 2))))) + ((q11EdgeS001G018082P07LogK : Rat) * L2.lo))) = N3.frac (543494943872) 1099511627776 := root129_rdn_cert (543494943872 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (63713258416664183167255440511026364621545314452156405800179300882560772286385420895415961460924110671361510150895002236056501823991857211105869824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((543494943875 : Int)-1) * 63713258416664183167255440511026364621545314452156405800179300882560772286385420895415961460924110671361510150895002236056501823991857211105869824000000000000000000000 < (31493831381528257209006821825272223665627392741533957945995457654778018822894900427234909032889629589893598835202004499165851882116245865824671890451331241082808811807 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12446645621946118232046178792094204216422515743377954403133340722400441432527875395065977828617755311133025503288479176113694004108589424424106013121401480111017951231 rfl
  have hInt119 : (31493831381528257209006821825272223665627392741533957945995457654778018822894900427234909032889629589893598835202004499165851882116245865824671890451331241082808811807 : Int) * 1099511627776 ≤ (543494943875 : Int) * 63713258416664183167255440511026364621545314452156405800179300882560772286385420895415961460924110671361510150895002236056501823991857211105869824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51266612794718064935209261718932160405122798708778451397045960160160330853857545500349983632306355360228484647606523059942807819883267786681763810878598519888982048768 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G018082P07LogY * q11EdgeS001G018082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082P07LogY) * q11EdgeS001G018082P07LogP6) / ((1 : Rat) - (q11EdgeS001G018082P07LogY ^ 2))))) + ((q11EdgeS001G018082P07LogUp - q11EdgeS001G018082P07LogDown) / q11EdgeS001G018082P07LogDown)) + ((q11EdgeS001G018082P07LogK : Rat) * L2.hi))) = N3.frac (543494943875) 1099511627776 := root129_rup_cert (543494943875 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G018082P07LogPositive.lo = N3.frac (4246054249) (8589934592) := rfl
  have hBridge122 : q11EdgeS001G018082P07LogPositive.hi = N3.frac (543494943875) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (543494943872 : Int) * 8589934592 = (4246054249 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G018082P07LogY * q11EdgeS001G018082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082P07LogY) * q11EdgeS001G018082P07LogP6) / ((1 : Rat) - (q11EdgeS001G018082P07LogY ^ 2))))) + ((q11EdgeS001G018082P07LogK : Rat) * L2.lo))) = q11EdgeS001G018082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (543494943875 : Int) * 1099511627776 = (543494943875 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G018082P07LogY * q11EdgeS001G018082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082P07LogY) * q11EdgeS001G018082P07LogP6) / ((1 : Rat) - (q11EdgeS001G018082P07LogY ^ 2))))) + ((q11EdgeS001G018082P07LogUp - q11EdgeS001G018082P07LogDown) / q11EdgeS001G018082P07LogDown)) + ((q11EdgeS001G018082P07LogK : Rat) * L2.hi))) = q11EdgeS001G018082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G018082P07LogValue : QI := ⟨((4246054249 : Rat) / 8589934592), ((543494943875 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G018082P07LogValue_exact : logI q11EdgeS001G018082P07LogArgument = q11EdgeS001G018082P07LogValue := by
  refine q11LogI082_exact q11EdgeS001G018082P07LogArgument q11EdgeS001G018082P07LogK q11EdgeS001G018082P07LogPositive q11EdgeS001G018082P07LogValue q11EdgeS001G018082P07LogK_exact q11EdgeS001G018082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P07LogArgument = N3.frac (642959404287892472523574098519667904855369) (392201530262970804789091984648254000390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (392201530262970804789091984648254000390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392201530262970804789091984648254000390624 rfl
  have hInt7 : (0 : Int) * 392201530262970804789091984648254000390625 < (642959404287892472523574098519667904855369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 642959404287892472523574098519667904855368 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G018082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G018082P07LogPositive.lo = N3.frac (4246054249) (8589934592) := rfl
  have hBridge10 : q11EdgeS001G018082P07LogPositive.hi = N3.frac (543494943875) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G018082P07LogValue.lo = N3.frac (4246054249) (8589934592) := rfl
  have hBridge12 : q11EdgeS001G018082P07LogValue.hi = N3.frac (543494943875) (1099511627776) := rfl
  have hInt13 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4246054249 : Int) * 8589934592 = (4246054249 : Int) * 8589934592 := rfl
  have hBridge16 : q11EdgeS001G018082P07LogPositive.lo = q11EdgeS001G018082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (543494943875 : Int) * 1099511627776 = (543494943875 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G018082P07LogPositive.hi = q11EdgeS001G018082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G018082P07AtanMagnitude : Rat := ((799268306375261314787 : Rat) / 64261798231250000000)
def q11EdgeS001G018082P07AtanReduced : Rat := ((64261798231250000000 : Rat) / 799268306375261314787)
def q11EdgeS001G018082P07AtanRatio : Rat := ((64261798231250000000 : Rat) / 799268306375261314787)
def q11EdgeS001G018082P07AtanDown : Rat := ((88401596577 : Rat) / 1099511627776)
def q11EdgeS001G018082P07AtanUp : Rat := ((44200798289 : Rat) / 549755813888)
def q11EdgeS001G018082P07AtanIndex : Nat := 0
theorem q11EdgeS001G018082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G018082P07AtanArgument = q11EdgeS001G018082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS001G018082P07AtanArgument = N3.frac (799268306375261314787) (64261798231250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (64261798231250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64261798231249999999 rfl
  have hInt5 : (0 : Int) * 64261798231250000000 ≤ (799268306375261314787 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 799268306375261314787 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G018082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G018082P07AtanMagnitude = N3.frac (799268306375261314787) (64261798231250000000) := rfl
  have hInt8 : (64261798231250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (64261798231250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (799268306375261314787 : Int) * 64261798231250000000 = (799268306375261314787 : Int) * 64261798231250000000 := rfl
  have hBridge11 : q11EdgeS001G018082P07AtanArgument = q11EdgeS001G018082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G018082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS001G018082P07AtanMagnitude = q11EdgeS001G018082P07AtanReduced := by
  have hBridge1 : q11EdgeS001G018082P07AtanMagnitude = N3.frac (799268306375261314787) (64261798231250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (64261798231250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64261798231249999999 rfl
  have hInt5 : (1 : Int) * 64261798231250000000 < (799268306375261314787 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 735006508144011314786 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G018082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (64261798231250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (799268306375261314787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (799268306375261314787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 64261798231250000000 * (799268306375261314787 : Int) = (64261798231250000000 : Int) * 1 * (799268306375261314787 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G018082P07AtanMagnitude) = N3.frac (64261798231250000000) (799268306375261314787) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G018082P07AtanReduced = N3.frac (64261798231250000000) (799268306375261314787) := rfl
  have hInt14 : (799268306375261314787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (799268306375261314787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (64261798231250000000 : Int) * 799268306375261314787 = (64261798231250000000 : Int) * 799268306375261314787 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G018082P07AtanMagnitude) = q11EdgeS001G018082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G018082P07AtanIndex_exact : atIdx q11EdgeS001G018082P07AtanReduced = q11EdgeS001G018082P07AtanIndex := by
  have hBridge1 : q11EdgeS001G018082P07AtanReduced = N3.frac (64261798231250000000) (799268306375261314787) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (799268306375261314787 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 799268306375261314786 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (64261798231250000000 : Int) * 8 < (1 : Int) * 799268306375261314787 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 285173920525261314786 rfl
  have hBridge13 : q11EdgeS001G018082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G018082P07AtanIndex]
theorem q11EdgeS001G018082P07AtanRatio_exact : (q11EdgeS001G018082P07AtanReduced - (q11EdgeS001G018082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS001G018082P07AtanReduced * ((q11EdgeS001G018082P07AtanIndex : Rat) / 4)) = q11EdgeS001G018082P07AtanRatio := by
  have hBridge1 : q11EdgeS001G018082P07AtanReduced = N3.frac (64261798231250000000) (799268306375261314787) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G018082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G018082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G018082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G018082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (799268306375261314787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (799268306375261314787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((64261798231250000000 : Int) * 1 - (0 : Int) * 799268306375261314787) * (799268306375261314787 : Int) = (64261798231250000000 : Int) * 799268306375261314787 * 1 := rfl
  have hBridge16 : (q11EdgeS001G018082P07AtanReduced - ((q11EdgeS001G018082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (64261798231250000000) (799268306375261314787) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (799268306375261314787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (64261798231250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 799268306375261314787 * 1 := rfl
  have hBridge22 : (q11EdgeS001G018082P07AtanReduced * ((q11EdgeS001G018082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G018082P07AtanReduced * ((q11EdgeS001G018082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (799268306375261314787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (799268306375261314787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (64261798231250000000 : Int) * 1 * (799268306375261314787 : Int) = (64261798231250000000 : Int) * 799268306375261314787 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G018082P07AtanReduced - ((q11EdgeS001G018082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G018082P07AtanReduced * ((q11EdgeS001G018082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (64261798231250000000) (799268306375261314787) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G018082P07AtanRatio = N3.frac (64261798231250000000) (799268306375261314787) := rfl
  have hInt35 : (799268306375261314787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (799268306375261314787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (64261798231250000000 : Int) * 799268306375261314787 = (64261798231250000000 : Int) * 799268306375261314787 := rfl
  have hBridge38 : ((q11EdgeS001G018082P07AtanReduced - ((q11EdgeS001G018082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G018082P07AtanReduced * ((q11EdgeS001G018082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G018082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G018082P07AtanDown_exact : rdn q11EdgeS001G018082P07AtanRatio = q11EdgeS001G018082P07AtanDown := by
  have hBridge1 : q11EdgeS001G018082P07AtanRatio = N3.frac (64261798231250000000) (799268306375261314787) := rfl
  have hInt2 : 0 < (799268306375261314787 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (88401596577 : Int) * 799268306375261314787 ≤ (64261798231250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86677248445021315901 rfl
  have hInt4 : (64261798231250000000 : Int) * 1099511627776 < ((88401596577 : Int)+1) * 799268306375261314787 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 712591057930239998885 rfl
  have hBridge5 : (rdn q11EdgeS001G018082P07AtanRatio) = N3.frac (88401596577) 1099511627776 := root129_rdn_cert (88401596577 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G018082P07AtanDown = N3.frac (88401596577) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (88401596577 : Int) * 1099511627776 = (88401596577 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G018082P07AtanRatio) = q11EdgeS001G018082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G018082P07AtanUp_exact : rup q11EdgeS001G018082P07AtanRatio = q11EdgeS001G018082P07AtanUp := by
  have hBridge1 : q11EdgeS001G018082P07AtanRatio = N3.frac (64261798231250000000) (799268306375261314787) := rfl
  have hInt2 : 0 < (799268306375261314787 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((88401596578 : Int)-1) * 799268306375261314787 < (64261798231250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86677248445021315900 rfl
  have hInt4 : (64261798231250000000 : Int) * 1099511627776 ≤ (88401596578 : Int) * 799268306375261314787 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 712591057930239998886 rfl
  have hBridge5 : (rup q11EdgeS001G018082P07AtanRatio) = N3.frac (88401596578) 1099511627776 := root129_rup_cert (88401596578 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G018082P07AtanUp = N3.frac (44200798289) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (88401596578 : Int) * 549755813888 = (44200798289 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G018082P07AtanRatio) = q11EdgeS001G018082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G018082P07AtanH0 : Rat := ((141718897424498196332739851059965217766072475269635007411445059506945016529982643081381630544796212358760016727093505055931 : Rat) / (55 * 2 ^ 400))
def q11EdgeS001G018082P07AtanH1 : Rat := ((117025728528710006192572052090052419214793872522773544407851979491531519950431869966083877172009743 : Rat) / (165 * 2 ^ 320))
def q11EdgeS001G018082P07AtanH2 : Rat := ((19346026908048897960228123683125276504511290592153149997459192249696731451 : Rat) / (55 * 2 ^ 240))
def q11EdgeS001G018082P07AtanH3 : Rat := ((15996116349113159437608159203643684458058797496711 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G018082P07AtanH4 : Rat := ((13227850435264656998715575 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G018082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G018082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G018082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G018082P07AtanP1 : Rat := ((7814842277362658116929 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G018082P07AtanP2 : Rat := ((61071759820054776697679438124440488236391041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G018082P07AtanP3 : Rat := ((477266170594702150806700950055295128594562236146375308139946033089 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G018082P07AtanP4 : Rat := ((3729759847518457051048825793463370203474825165105802161230892378741293057616740265063681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G018082P07AtanP5 : Rat := ((29147484940796939383243548809670545303711146120582515574419919850668566911166473497877668101156923877729155649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G018082P07AtanP6 : Rat := ((227782997594131335966223793710620067948588089083973251225426548066737186306937629833909141752673340322515805421146025001347482881921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G018082P07AtanH6_exact : hsum (-q11EdgeS001G018082P07AtanDown ^ 2) 6 0 = q11EdgeS001G018082P07AtanH6 := by
  have hBridge1 : q11EdgeS001G018082P07AtanDown = N3.frac (88401596577) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88401596577 : Int) * (88401596577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7814842277362658116929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082P07AtanDown * q11EdgeS001G018082P07AtanDown) = N3.frac (7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P07AtanDown ^ 2) = (q11EdgeS001G018082P07AtanDown * q11EdgeS001G018082P07AtanDown) := pow_two q11EdgeS001G018082P07AtanDown
  have hBridge8 : (q11EdgeS001G018082P07AtanDown ^ 2) = N3.frac (7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P07AtanDown ^ 2)) = N3.frac (-7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G018082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G018082P07AtanH5_exact : hsum (-q11EdgeS001G018082P07AtanDown ^ 2) 5 1 = q11EdgeS001G018082P07AtanH5 := by
  have hBridge1 : q11EdgeS001G018082P07AtanDown = N3.frac (88401596577) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88401596577 : Int) * (88401596577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7814842277362658116929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082P07AtanDown * q11EdgeS001G018082P07AtanDown) = N3.frac (7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P07AtanDown ^ 2) = (q11EdgeS001G018082P07AtanDown * q11EdgeS001G018082P07AtanDown) := pow_two q11EdgeS001G018082P07AtanDown
  have hBridge8 : (q11EdgeS001G018082P07AtanDown ^ 2) = N3.frac (7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P07AtanDown ^ 2)) = N3.frac (-7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7814842277362658116929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P07AtanDown ^ 2)) * q11EdgeS001G018082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G018082P07AtanDown ^ 2)) * q11EdgeS001G018082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G018082P07AtanDown ^ 2)) * q11EdgeS001G018082P07AtanH6)) = q11EdgeS001G018082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P07AtanDown ^ 2) 5 0 q11EdgeS001G018082P07AtanH6 q11EdgeS001G018082P07AtanH5 q11EdgeS001G018082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_86ff42baec5d8f08 : q11EdgeS001G018082P07AtanH4 = N3.frac (13227850435264656998715575) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G018082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P07AtanH4_exact : hsum (-q11EdgeS001G018082P07AtanDown ^ 2) 4 2 = q11EdgeS001G018082P07AtanH4 := by
  have hBridge1 : q11EdgeS001G018082P07AtanDown = N3.frac (88401596577) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88401596577 : Int) * (88401596577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7814842277362658116929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082P07AtanDown * q11EdgeS001G018082P07AtanDown) = N3.frac (7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P07AtanDown ^ 2) = (q11EdgeS001G018082P07AtanDown * q11EdgeS001G018082P07AtanDown) := pow_two q11EdgeS001G018082P07AtanDown
  have hBridge8 : (q11EdgeS001G018082P07AtanDown ^ 2) = N3.frac (7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P07AtanDown ^ 2)) = N3.frac (-7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P07AtanH4 = N3.frac (13227850435264656998715575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_86ff42baec5d8f08
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7814842277362658116929 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7814842277362658116929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P07AtanDown ^ 2)) * q11EdgeS001G018082P07AtanH5) = N3.frac (-7814842277362658116929) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7814842277362658116929 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13227850435264656998715575 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G018082P07AtanDown ^ 2)) * q11EdgeS001G018082P07AtanH5)) = N3.frac (13227850435264656998715575) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13227850435264656998715575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13227850435264656998715575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G018082P07AtanDown ^ 2)) * q11EdgeS001G018082P07AtanH5)) = q11EdgeS001G018082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P07AtanDown ^ 2) 4 1 q11EdgeS001G018082P07AtanH5 q11EdgeS001G018082P07AtanH4 q11EdgeS001G018082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bd4851c8ce6ab4c0 : q11EdgeS001G018082P07AtanH3 = N3.frac (15996116349113159437608159203643684458058797496711) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G018082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P07AtanH3_exact : hsum (-q11EdgeS001G018082P07AtanDown ^ 2) 3 3 = q11EdgeS001G018082P07AtanH3 := by
  have hBridge1 : q11EdgeS001G018082P07AtanDown = N3.frac (88401596577) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88401596577 : Int) * (88401596577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7814842277362658116929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082P07AtanDown * q11EdgeS001G018082P07AtanDown) = N3.frac (7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P07AtanDown ^ 2) = (q11EdgeS001G018082P07AtanDown * q11EdgeS001G018082P07AtanDown) := pow_two q11EdgeS001G018082P07AtanDown
  have hBridge8 : (q11EdgeS001G018082P07AtanDown ^ 2) = N3.frac (7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P07AtanDown ^ 2)) = N3.frac (-7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P07AtanH3 = N3.frac (15996116349113159437608159203643684458058797496711) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bd4851c8ce6ab4c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P07AtanH4 = N3.frac (13227850435264656998715575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_86ff42baec5d8f08
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7814842277362658116929 : Int) * (13227850435264656998715575 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-11485951646681808947481993747918394022351496575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P07AtanDown ^ 2)) * q11EdgeS001G018082P07AtanH4) = N3.frac (-11485951646681808947481993747918394022351496575) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-11485951646681808947481993747918394022351496575 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15996116349113159437608159203643684458058797496711 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G018082P07AtanDown ^ 2)) * q11EdgeS001G018082P07AtanH4)) = N3.frac (15996116349113159437608159203643684458058797496711) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15996116349113159437608159203643684458058797496711 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15996116349113159437608159203643684458058797496711 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G018082P07AtanDown ^ 2)) * q11EdgeS001G018082P07AtanH4)) = q11EdgeS001G018082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P07AtanDown ^ 2) 3 2 q11EdgeS001G018082P07AtanH4 q11EdgeS001G018082P07AtanH3 q11EdgeS001G018082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_120fe73eb739c3c6 : q11EdgeS001G018082P07AtanH2 = N3.frac (19346026908048897960228123683125276504511290592153149997459192249696731451) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G018082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P07AtanH2_exact : hsum (-q11EdgeS001G018082P07AtanDown ^ 2) 2 4 = q11EdgeS001G018082P07AtanH2 := by
  have hBridge1 : q11EdgeS001G018082P07AtanDown = N3.frac (88401596577) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88401596577 : Int) * (88401596577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7814842277362658116929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082P07AtanDown * q11EdgeS001G018082P07AtanDown) = N3.frac (7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P07AtanDown ^ 2) = (q11EdgeS001G018082P07AtanDown * q11EdgeS001G018082P07AtanDown) := pow_two q11EdgeS001G018082P07AtanDown
  have hBridge8 : (q11EdgeS001G018082P07AtanDown ^ 2) = N3.frac (7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P07AtanDown ^ 2)) = N3.frac (-7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P07AtanH2 = N3.frac (19346026908048897960228123683125276504511290592153149997459192249696731451) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_120fe73eb739c3c6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P07AtanH3 = N3.frac (15996116349113159437608159203643684458058797496711) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bd4851c8ce6ab4c0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7814842277362658116929 : Int) * (15996116349113159437608159203643684458058797496711 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-17858160902665933037629765009365433918206454695731708375695192904417217 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P07AtanDown ^ 2)) * q11EdgeS001G018082P07AtanH3) = N3.frac (-17858160902665933037629765009365433918206454695731708375695192904417217) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-17858160902665933037629765009365433918206454695731708375695192904417217 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19346026908048897960228123683125276504511290592153149997459192249696731451 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G018082P07AtanDown ^ 2)) * q11EdgeS001G018082P07AtanH3)) = N3.frac (19346026908048897960228123683125276504511290592153149997459192249696731451) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19346026908048897960228123683125276504511290592153149997459192249696731451 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19346026908048897960228123683125276504511290592153149997459192249696731451 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G018082P07AtanDown ^ 2)) * q11EdgeS001G018082P07AtanH3)) = q11EdgeS001G018082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P07AtanDown ^ 2) 2 3 q11EdgeS001G018082P07AtanH3 q11EdgeS001G018082P07AtanH2 q11EdgeS001G018082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_eb0a48d7e91a01fb : q11EdgeS001G018082P07AtanH1 = N3.frac (117025728528710006192572052090052419214793872522773544407851979491531519950431869966083877172009743) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G018082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P07AtanH1_exact : hsum (-q11EdgeS001G018082P07AtanDown ^ 2) 1 5 = q11EdgeS001G018082P07AtanH1 := by
  have hBridge1 : q11EdgeS001G018082P07AtanDown = N3.frac (88401596577) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88401596577 : Int) * (88401596577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7814842277362658116929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082P07AtanDown * q11EdgeS001G018082P07AtanDown) = N3.frac (7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P07AtanDown ^ 2) = (q11EdgeS001G018082P07AtanDown * q11EdgeS001G018082P07AtanDown) := pow_two q11EdgeS001G018082P07AtanDown
  have hBridge8 : (q11EdgeS001G018082P07AtanDown ^ 2) = N3.frac (7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P07AtanDown ^ 2)) = N3.frac (-7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P07AtanH1 = N3.frac (117025728528710006192572052090052419214793872522773544407851979491531519950431869966083877172009743) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_eb0a48d7e91a01fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P07AtanH2 = N3.frac (19346026908048897960228123683125276504511290592153149997459192249696731451) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_120fe73eb739c3c6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-7814842277362658116929 : Int) * (19346026908048897960228123683125276504511290592153149997459192249696731451 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-151186148980016113051380583090982362784958735614119313078436312896854989167786761726345869833979 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P07AtanDown ^ 2)) * q11EdgeS001G018082P07AtanH2) = N3.frac (-151186148980016113051380583090982362784958735614119313078436312896854989167786761726345869833979) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-151186148980016113051380583090982362784958735614119313078436312896854989167786761726345869833979 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117025728528710006192572052090052419214793872522773544407851979491531519950431869966083877172009743 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G018082P07AtanDown ^ 2)) * q11EdgeS001G018082P07AtanH2)) = N3.frac (117025728528710006192572052090052419214793872522773544407851979491531519950431869966083877172009743) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117025728528710006192572052090052419214793872522773544407851979491531519950431869966083877172009743 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117025728528710006192572052090052419214793872522773544407851979491531519950431869966083877172009743 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G018082P07AtanDown ^ 2)) * q11EdgeS001G018082P07AtanH2)) = q11EdgeS001G018082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P07AtanDown ^ 2) 1 4 q11EdgeS001G018082P07AtanH2 q11EdgeS001G018082P07AtanH1 q11EdgeS001G018082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5efbbe91f3a2ca18 : q11EdgeS001G018082P07AtanH0 = N3.frac (141718897424498196332739851059965217766072475269635007411445059506945016529982643081381630544796212358760016727093505055931) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G018082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P07AtanH0_exact : hsum (-q11EdgeS001G018082P07AtanDown ^ 2) 0 6 = q11EdgeS001G018082P07AtanH0 := by
  have hBridge1 : q11EdgeS001G018082P07AtanDown = N3.frac (88401596577) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88401596577 : Int) * (88401596577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7814842277362658116929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082P07AtanDown * q11EdgeS001G018082P07AtanDown) = N3.frac (7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P07AtanDown ^ 2) = (q11EdgeS001G018082P07AtanDown * q11EdgeS001G018082P07AtanDown) := pow_two q11EdgeS001G018082P07AtanDown
  have hBridge8 : (q11EdgeS001G018082P07AtanDown ^ 2) = N3.frac (7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P07AtanDown ^ 2)) = N3.frac (-7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P07AtanH0 = N3.frac (141718897424498196332739851059965217766072475269635007411445059506945016529982643081381630544796212358760016727093505055931) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5efbbe91f3a2ca18
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P07AtanH1 = N3.frac (117025728528710006192572052090052419214793872522773544407851979491531519950431869966083877172009743) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_eb0a48d7e91a01fb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-7814842277362658116929 : Int) * (117025728528710006192572052090052419214793872522773544407851979491531519950431869966083877172009743 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-304845870281776098335703400200435322061343335972285794241205102790602680943622623248863885611368370214657731407607079749 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P07AtanDown ^ 2)) * q11EdgeS001G018082P07AtanH1) = N3.frac (-304845870281776098335703400200435322061343335972285794241205102790602680943622623248863885611368370214657731407607079749) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-304845870281776098335703400200435322061343335972285794241205102790602680943622623248863885611368370214657731407607079749 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141718897424498196332739851059965217766072475269635007411445059506945016529982643081381630544796212358760016727093505055931 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G018082P07AtanDown ^ 2)) * q11EdgeS001G018082P07AtanH1)) = N3.frac (141718897424498196332739851059965217766072475269635007411445059506945016529982643081381630544796212358760016727093505055931) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141718897424498196332739851059965217766072475269635007411445059506945016529982643081381630544796212358760016727093505055931 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141718897424498196332739851059965217766072475269635007411445059506945016529982643081381630544796212358760016727093505055931 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G018082P07AtanDown ^ 2)) * q11EdgeS001G018082P07AtanH1)) = q11EdgeS001G018082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P07AtanDown ^ 2) 0 5 q11EdgeS001G018082P07AtanH1 q11EdgeS001G018082P07AtanH0 q11EdgeS001G018082P07AtanH1_exact hBridge33
theorem q11EdgeS001G018082P07AtanP0_exact : (q11EdgeS001G018082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G018082P07AtanP0 := by
  have hBridge1 : q11EdgeS001G018082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G018082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2f65c3bf8f0d6931 : q11EdgeS001G018082P07AtanP1 = N3.frac (7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G018082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P07AtanP1_exact : (q11EdgeS001G018082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G018082P07AtanP1 := by
  have hBridge1 : q11EdgeS001G018082P07AtanP1 = N3.frac (7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2f65c3bf8f0d6931
  have hBridge2 : q11EdgeS001G018082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G018082P07AtanDown = N3.frac (88401596577) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (88401596577 : Int) * (88401596577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7814842277362658116929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082P07AtanDown * q11EdgeS001G018082P07AtanDown) = N3.frac (7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P07AtanDown ^ 2) = (q11EdgeS001G018082P07AtanDown * q11EdgeS001G018082P07AtanDown) := pow_two q11EdgeS001G018082P07AtanDown
  have hBridge10 : (q11EdgeS001G018082P07AtanDown ^ 2) = N3.frac (7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7814842277362658116929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7814842277362658116929 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P07AtanP0 * (q11EdgeS001G018082P07AtanDown ^ 2)) = N3.frac (7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7814842277362658116929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7814842277362658116929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P07AtanP0 * (q11EdgeS001G018082P07AtanDown ^ 2)) = q11EdgeS001G018082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P07AtanDown ^ 2) 0 q11EdgeS001G018082P07AtanP0 q11EdgeS001G018082P07AtanP1 q11EdgeS001G018082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9e97a47c52fadc0e : q11EdgeS001G018082P07AtanP2 = N3.frac (61071759820054776697679438124440488236391041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G018082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P07AtanP2_exact : (q11EdgeS001G018082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G018082P07AtanP2 := by
  have hBridge1 : q11EdgeS001G018082P07AtanP2 = N3.frac (61071759820054776697679438124440488236391041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9e97a47c52fadc0e
  have hBridge2 : q11EdgeS001G018082P07AtanP1 = N3.frac (7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2f65c3bf8f0d6931
  have hBridge3 : q11EdgeS001G018082P07AtanDown = N3.frac (88401596577) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (88401596577 : Int) * (88401596577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7814842277362658116929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082P07AtanDown * q11EdgeS001G018082P07AtanDown) = N3.frac (7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P07AtanDown ^ 2) = (q11EdgeS001G018082P07AtanDown * q11EdgeS001G018082P07AtanDown) := pow_two q11EdgeS001G018082P07AtanDown
  have hBridge10 : (q11EdgeS001G018082P07AtanDown ^ 2) = N3.frac (7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7814842277362658116929 : Int) * (7814842277362658116929 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (61071759820054776697679438124440488236391041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P07AtanP1 * (q11EdgeS001G018082P07AtanDown ^ 2)) = N3.frac (61071759820054776697679438124440488236391041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61071759820054776697679438124440488236391041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (61071759820054776697679438124440488236391041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P07AtanP1 * (q11EdgeS001G018082P07AtanDown ^ 2)) = q11EdgeS001G018082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P07AtanDown ^ 2) 1 q11EdgeS001G018082P07AtanP1 q11EdgeS001G018082P07AtanP2 q11EdgeS001G018082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8e5996c6a4d5bd30 : q11EdgeS001G018082P07AtanP3 = N3.frac (477266170594702150806700950055295128594562236146375308139946033089) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G018082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P07AtanP3_exact : (q11EdgeS001G018082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G018082P07AtanP3 := by
  have hBridge1 : q11EdgeS001G018082P07AtanP3 = N3.frac (477266170594702150806700950055295128594562236146375308139946033089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8e5996c6a4d5bd30
  have hBridge2 : q11EdgeS001G018082P07AtanP2 = N3.frac (61071759820054776697679438124440488236391041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9e97a47c52fadc0e
  have hBridge3 : q11EdgeS001G018082P07AtanDown = N3.frac (88401596577) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (88401596577 : Int) * (88401596577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7814842277362658116929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082P07AtanDown * q11EdgeS001G018082P07AtanDown) = N3.frac (7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P07AtanDown ^ 2) = (q11EdgeS001G018082P07AtanDown * q11EdgeS001G018082P07AtanDown) := pow_two q11EdgeS001G018082P07AtanDown
  have hBridge10 : (q11EdgeS001G018082P07AtanDown ^ 2) = N3.frac (7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (61071759820054776697679438124440488236391041 : Int) * (7814842277362658116929 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (477266170594702150806700950055295128594562236146375308139946033089 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P07AtanP2 * (q11EdgeS001G018082P07AtanDown ^ 2)) = N3.frac (477266170594702150806700950055295128594562236146375308139946033089) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (477266170594702150806700950055295128594562236146375308139946033089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (477266170594702150806700950055295128594562236146375308139946033089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P07AtanP2 * (q11EdgeS001G018082P07AtanDown ^ 2)) = q11EdgeS001G018082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P07AtanDown ^ 2) 2 q11EdgeS001G018082P07AtanP2 q11EdgeS001G018082P07AtanP3 q11EdgeS001G018082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f48da87553fc679a : q11EdgeS001G018082P07AtanP4 = N3.frac (3729759847518457051048825793463370203474825165105802161230892378741293057616740265063681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G018082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P07AtanP4_exact : (q11EdgeS001G018082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G018082P07AtanP4 := by
  have hBridge1 : q11EdgeS001G018082P07AtanP4 = N3.frac (3729759847518457051048825793463370203474825165105802161230892378741293057616740265063681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f48da87553fc679a
  have hBridge2 : q11EdgeS001G018082P07AtanP3 = N3.frac (477266170594702150806700950055295128594562236146375308139946033089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8e5996c6a4d5bd30
  have hBridge3 : q11EdgeS001G018082P07AtanDown = N3.frac (88401596577) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (88401596577 : Int) * (88401596577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7814842277362658116929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082P07AtanDown * q11EdgeS001G018082P07AtanDown) = N3.frac (7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P07AtanDown ^ 2) = (q11EdgeS001G018082P07AtanDown * q11EdgeS001G018082P07AtanDown) := pow_two q11EdgeS001G018082P07AtanDown
  have hBridge10 : (q11EdgeS001G018082P07AtanDown ^ 2) = N3.frac (7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (477266170594702150806700950055295128594562236146375308139946033089 : Int) * (7814842277362658116929 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3729759847518457051048825793463370203474825165105802161230892378741293057616740265063681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P07AtanP3 * (q11EdgeS001G018082P07AtanDown ^ 2)) = N3.frac (3729759847518457051048825793463370203474825165105802161230892378741293057616740265063681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3729759847518457051048825793463370203474825165105802161230892378741293057616740265063681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3729759847518457051048825793463370203474825165105802161230892378741293057616740265063681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P07AtanP3 * (q11EdgeS001G018082P07AtanDown ^ 2)) = q11EdgeS001G018082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P07AtanDown ^ 2) 3 q11EdgeS001G018082P07AtanP3 q11EdgeS001G018082P07AtanP4 q11EdgeS001G018082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_199631505427bf18 : q11EdgeS001G018082P07AtanP5 = N3.frac (29147484940796939383243548809670545303711146120582515574419919850668566911166473497877668101156923877729155649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G018082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P07AtanP5_exact : (q11EdgeS001G018082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G018082P07AtanP5 := by
  have hBridge1 : q11EdgeS001G018082P07AtanP5 = N3.frac (29147484940796939383243548809670545303711146120582515574419919850668566911166473497877668101156923877729155649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_199631505427bf18
  have hBridge2 : q11EdgeS001G018082P07AtanP4 = N3.frac (3729759847518457051048825793463370203474825165105802161230892378741293057616740265063681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f48da87553fc679a
  have hBridge3 : q11EdgeS001G018082P07AtanDown = N3.frac (88401596577) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (88401596577 : Int) * (88401596577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7814842277362658116929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082P07AtanDown * q11EdgeS001G018082P07AtanDown) = N3.frac (7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P07AtanDown ^ 2) = (q11EdgeS001G018082P07AtanDown * q11EdgeS001G018082P07AtanDown) := pow_two q11EdgeS001G018082P07AtanDown
  have hBridge10 : (q11EdgeS001G018082P07AtanDown ^ 2) = N3.frac (7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3729759847518457051048825793463370203474825165105802161230892378741293057616740265063681 : Int) * (7814842277362658116929 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (29147484940796939383243548809670545303711146120582515574419919850668566911166473497877668101156923877729155649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P07AtanP4 * (q11EdgeS001G018082P07AtanDown ^ 2)) = N3.frac (29147484940796939383243548809670545303711146120582515574419919850668566911166473497877668101156923877729155649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29147484940796939383243548809670545303711146120582515574419919850668566911166473497877668101156923877729155649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (29147484940796939383243548809670545303711146120582515574419919850668566911166473497877668101156923877729155649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P07AtanP4 * (q11EdgeS001G018082P07AtanDown ^ 2)) = q11EdgeS001G018082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P07AtanDown ^ 2) 4 q11EdgeS001G018082P07AtanP4 q11EdgeS001G018082P07AtanP5 q11EdgeS001G018082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a556a390a6d33794 : q11EdgeS001G018082P07AtanP6 = N3.frac (227782997594131335966223793710620067948588089083973251225426548066737186306937629833909141752673340322515805421146025001347482881921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G018082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P07AtanP6_exact : (q11EdgeS001G018082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G018082P07AtanP6 := by
  have hBridge1 : q11EdgeS001G018082P07AtanP6 = N3.frac (227782997594131335966223793710620067948588089083973251225426548066737186306937629833909141752673340322515805421146025001347482881921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a556a390a6d33794
  have hBridge2 : q11EdgeS001G018082P07AtanP5 = N3.frac (29147484940796939383243548809670545303711146120582515574419919850668566911166473497877668101156923877729155649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_199631505427bf18
  have hBridge3 : q11EdgeS001G018082P07AtanDown = N3.frac (88401596577) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (88401596577 : Int) * (88401596577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7814842277362658116929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082P07AtanDown * q11EdgeS001G018082P07AtanDown) = N3.frac (7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P07AtanDown ^ 2) = (q11EdgeS001G018082P07AtanDown * q11EdgeS001G018082P07AtanDown) := pow_two q11EdgeS001G018082P07AtanDown
  have hBridge10 : (q11EdgeS001G018082P07AtanDown ^ 2) = N3.frac (7814842277362658116929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29147484940796939383243548809670545303711146120582515574419919850668566911166473497877668101156923877729155649 : Int) * (7814842277362658116929 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (227782997594131335966223793710620067948588089083973251225426548066737186306937629833909141752673340322515805421146025001347482881921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P07AtanP5 * (q11EdgeS001G018082P07AtanDown ^ 2)) = N3.frac (227782997594131335966223793710620067948588089083973251225426548066737186306937629833909141752673340322515805421146025001347482881921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (227782997594131335966223793710620067948588089083973251225426548066737186306937629833909141752673340322515805421146025001347482881921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (227782997594131335966223793710620067948588089083973251225426548066737186306937629833909141752673340322515805421146025001347482881921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P07AtanP5 * (q11EdgeS001G018082P07AtanDown ^ 2)) = q11EdgeS001G018082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P07AtanDown ^ 2) 5 q11EdgeS001G018082P07AtanP5 q11EdgeS001G018082P07AtanP6 q11EdgeS001G018082P07AtanP5_exact hBridge19
def q11EdgeS001G018082P07AtanSeries : QI := ⟨((196893273240865315510808311475700212702128261354200218439549999664148494048518270099770139900698431935397333171745717587970744675446242054240374314712014194921 : Rat) / (715 * 2 ^ 520)), ((196893273243099580726156891698731987139724442780374470366900528398504211089794974447028097217857827356588780066012663791345610512670076747218008857998577956631 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS001G018082P07AtanShifted : QI := ⟨((196893273240865315510808311475700212702128261354200218439549999664148494048518270099770139900698431935397333171745717587970744675446242054240374314712014194921 : Rat) / (715 * 2 ^ 520)), ((196893273243099580726156891698731987139724442780374470366900528398504211089794974447028097217857827356588780066012663791345610512670076747218008857998577956631 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS001G018082P07AtanPositive : QI := ⟨((69772727030286839410293055743960960428731321767126188305604316808496171482633164969154977276946939035827347059345684428256877001808053147349662747461401023693458748448249989 : Rat) / (13637542724609375 * 2 ^ 520)), ((69772727030329454637565459576215660885410214457871203303148026455357474344048442598636333244611327799528986659182974166347330779003718635148715750712210831709758493541984123 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS001G018082P07AtanValue : QI := ⟨((1638896978589 : Rat) / 1099511627776), ((1638896978591 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_84853af9b83d215e : q11EdgeS001G018082P07AtanSeries.lo = N3.frac (196893273240865315510808311475700212702128261354200218439549999664148494048518270099770139900698431935397333171745717587970744675446242054240374314712014194921) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_09c13adbc5a9eebc : q11EdgeS001G018082P07AtanSeries.hi = N3.frac (196893273243099580726156891698731987139724442780374470366900528398504211089794974447028097217857827356588780066012663791345610512670076747218008857998577956631) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P07AtanSeries_exact : atser q11EdgeS001G018082P07AtanRatio = q11EdgeS001G018082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G018082P07AtanRatio q11EdgeS001G018082P07AtanDown q11EdgeS001G018082P07AtanUp q11EdgeS001G018082P07AtanH0 q11EdgeS001G018082P07AtanP6 q11EdgeS001G018082P07AtanSeries
    q11EdgeS001G018082P07AtanDown_exact q11EdgeS001G018082P07AtanUp_exact q11EdgeS001G018082P07AtanH0_exact q11EdgeS001G018082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P07AtanDown = N3.frac (88401596577) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G018082P07AtanUp = N3.frac (44200798289) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G018082P07AtanH0 = N3.frac (141718897424498196332739851059965217766072475269635007411445059506945016529982643081381630544796212358760016727093505055931) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5efbbe91f3a2ca18
  have hBridge7 : q11EdgeS001G018082P07AtanP6 = N3.frac (227782997594131335966223793710620067948588089083973251225426548066737186306937629833909141752673340322515805421146025001347482881921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a556a390a6d33794
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (88401596577 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88401596577 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G018082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (88401596577 : Int) * (141718897424498196332739851059965217766072475269635007411445059506945016529982643081381630544796212358760016727093505055931 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (12528176797457733868871009170494111016608292116530083223222971203132711881004122038492479083199535491616724590666291939711322083148187 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G018082P07AtanDown * q11EdgeS001G018082P07AtanH0) = N3.frac (12528176797457733868871009170494111016608292116530083223222971203132711881004122038492479083199535491616724590666291939711322083148187) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (88401596577 : Int) * (227782997594131335966223793710620067948588089083973251225426548066737186306937629833909141752673340322515805421146025001347482881921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (20136380660416159944840166309704705127311412227948740831089228586941400016589988848877795464092135342454069300546380487176276063121993568784417 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G018082P07AtanDown * q11EdgeS001G018082P07AtanP6) = N3.frac (20136380660416159944840166309704705127311412227948740831089228586941400016589988848877795464092135342454069300546380487176276063121993568784417) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (20136380660416159944840166309704705127311412227948740831089228586941400016589988848877795464092135342454069300546380487176276063121993568784417 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (20136380660416159944840166309704705127311412227948740831089228586941400016589988848877795464092135342454069300546380487176276063121993568784417 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G018082P07AtanDown * q11EdgeS001G018082P07AtanP6) / (13 : Rat)) = N3.frac (20136380660416159944840166309704705127311412227948740831089228586941400016589988848877795464092135342454069300546380487176276063121993568784417) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((12528176797457733868871009170494111016608292116530083223222971203132711881004122038492479083199535491616724590666291939711322083148187 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (20136380660416159944840166309704705127311412227948740831089228586941400016589988848877795464092135342454069300546380487176276063121993568784417 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (196893273240865315510808311475700212702128261354200218439549999664148494048518270099770139900698431935397333171745717587970744675446242054240374314712014194921 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G018082P07AtanDown * q11EdgeS001G018082P07AtanH0) - ((q11EdgeS001G018082P07AtanDown * q11EdgeS001G018082P07AtanP6) / (13 : Rat))) = N3.frac (196893273240865315510808311475700212702128261354200218439549999664148494048518270099770139900698431935397333171745717587970744675446242054240374314712014194921) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((12528176797457733868871009170494111016608292116530083223222971203132711881004122038492479083199535491616724590666291939711322083148187 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (20136380660416159944840166309704705127311412227948740831089228586941400016589988848877795464092135342454069300546380487176276063121993568784417 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (196893273240867530512680957253294145120422328871764222694895074025639913863662833653771964799471808492898383306633387535593804777299831444607317734004580480791 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G018082P07AtanDown * q11EdgeS001G018082P07AtanH0) + ((q11EdgeS001G018082P07AtanDown * q11EdgeS001G018082P07AtanP6) / (13 : Rat))) = N3.frac (196893273240867530512680957253294145120422328871764222694895074025639913863662833653771964799471808492898383306633387535593804777299831444607317734004580480791) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((44200798289 : Int) * 1099511627776 - (88401596577 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G018082P07AtanUp - q11EdgeS001G018082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((196893273240867530512680957253294145120422328871764222694895074025639913863662833653771964799471808492898383306633387535593804777299831444607317734004580480791 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (196893273243099580726156891698731987139724442780374470366900528398504211089794974447028097217857827356588780066012663791345610512670076747218008857998577956631 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G018082P07AtanDown * q11EdgeS001G018082P07AtanH0) + ((q11EdgeS001G018082P07AtanDown * q11EdgeS001G018082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G018082P07AtanUp - q11EdgeS001G018082P07AtanDown)) = N3.frac (196893273243099580726156891698731987139724442780374470366900528398504211089794974447028097217857827356588780066012663791345610512670076747218008857998577956631) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G018082P07AtanSeries.lo = N3.frac (196893273240865315510808311475700212702128261354200218439549999664148494048518270099770139900698431935397333171745717587970744675446242054240374314712014194921) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84853af9b83d215e
  have hBridge52 : q11EdgeS001G018082P07AtanSeries.hi = N3.frac (196893273243099580726156891698731987139724442780374470366900528398504211089794974447028097217857827356588780066012663791345610512670076747218008857998577956631) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09c13adbc5a9eebc
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (196893273240865315510808311475700212702128261354200218439549999664148494048518270099770139900698431935397333171745717587970744675446242054240374314712014194921 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (196893273240865315510808311475700212702128261354200218439549999664148494048518270099770139900698431935397333171745717587970744675446242054240374314712014194921 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G018082P07AtanDown * q11EdgeS001G018082P07AtanH0) - ((q11EdgeS001G018082P07AtanDown * q11EdgeS001G018082P07AtanP6) / (13 : Rat))) = q11EdgeS001G018082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (196893273243099580726156891698731987139724442780374470366900528398504211089794974447028097217857827356588780066012663791345610512670076747218008857998577956631 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (196893273243099580726156891698731987139724442780374470366900528398504211089794974447028097217857827356588780066012663791345610512670076747218008857998577956631 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G018082P07AtanDown * q11EdgeS001G018082P07AtanH0) + ((q11EdgeS001G018082P07AtanDown * q11EdgeS001G018082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G018082P07AtanUp - q11EdgeS001G018082P07AtanDown)) = q11EdgeS001G018082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c6fa82dadd20bc3b : q11EdgeS001G018082P07AtanShifted.lo = N3.frac (196893273240865315510808311475700212702128261354200218439549999664148494048518270099770139900698431935397333171745717587970744675446242054240374314712014194921) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1c3e70501bf101d6 : q11EdgeS001G018082P07AtanShifted.hi = N3.frac (196893273243099580726156891698731987139724442780374470366900528398504211089794974447028097217857827356588780066012663791345610512670076747218008857998577956631) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P07AtanShifted_exact : atanS q11EdgeS001G018082P07AtanReduced = q11EdgeS001G018082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G018082P07AtanReduced q11EdgeS001G018082P07AtanRatio q11EdgeS001G018082P07AtanIndex q11EdgeS001G018082P07AtanSeries q11EdgeS001G018082P07AtanShifted
    q11EdgeS001G018082P07AtanIndex_exact q11EdgeS001G018082P07AtanRatio_exact q11EdgeS001G018082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P07AtanSeries.lo = N3.frac (196893273240865315510808311475700212702128261354200218439549999664148494048518270099770139900698431935397333171745717587970744675446242054240374314712014194921) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84853af9b83d215e
  have hBridge5 : q11EdgeS001G018082P07AtanSeries.hi = N3.frac (196893273243099580726156891698731987139724442780374470366900528398504211089794974447028097217857827356588780066012663791345610512670076747218008857998577956631) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09c13adbc5a9eebc
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (196893273240865315510808311475700212702128261354200218439549999664148494048518270099770139900698431935397333171745717587970744675446242054240374314712014194921 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (196893273240865315510808311475700212702128261354200218439549999664148494048518270099770139900698431935397333171745717587970744675446242054240374314712014194921 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G018082P07AtanSeries.lo) = N3.frac (196893273240865315510808311475700212702128261354200218439549999664148494048518270099770139900698431935397333171745717587970744675446242054240374314712014194921) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (196893273243099580726156891698731987139724442780374470366900528398504211089794974447028097217857827356588780066012663791345610512670076747218008857998577956631 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (196893273243099580726156891698731987139724442780374470366900528398504211089794974447028097217857827356588780066012663791345610512670076747218008857998577956631 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G018082P07AtanSeries.hi) = N3.frac (196893273243099580726156891698731987139724442780374470366900528398504211089794974447028097217857827356588780066012663791345610512670076747218008857998577956631) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G018082P07AtanShifted.lo = N3.frac (196893273240865315510808311475700212702128261354200218439549999664148494048518270099770139900698431935397333171745717587970744675446242054240374314712014194921) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6fa82dadd20bc3b
  have hBridge17 : q11EdgeS001G018082P07AtanShifted.hi = N3.frac (196893273243099580726156891698731987139724442780374470366900528398504211089794974447028097217857827356588780066012663791345610512670076747218008857998577956631) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c3e70501bf101d6
  have hInt18 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (196893273240865315510808311475700212702128261354200218439549999664148494048518270099770139900698431935397333171745717587970744675446242054240374314712014194921 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (196893273240865315510808311475700212702128261354200218439549999664148494048518270099770139900698431935397333171745717587970744675446242054240374314712014194921 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G018082P07AtanSeries.lo) = q11EdgeS001G018082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (196893273243099580726156891698731987139724442780374470366900528398504211089794974447028097217857827356588780066012663791345610512670076747218008857998577956631 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (196893273243099580726156891698731987139724442780374470366900528398504211089794974447028097217857827356588780066012663791345610512670076747218008857998577956631 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G018082P07AtanSeries.hi) = q11EdgeS001G018082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G018082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_acb02ebf90f55ae9 : q11EdgeS001G018082P07AtanPositive.lo = N3.frac (69772727030286839410293055743960960428731321767126188305604316808496171482633164969154977276946939035827347059345684428256877001808053147349662747461401023693458748448249989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_077c94f39ad59dc6 : q11EdgeS001G018082P07AtanPositive.hi = N3.frac (69772727030329454637565459576215660885410214457871203303148026455357474344048442598636333244611327799528986659182974166347330779003718635148715750712210831709758493541984123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P07AtanPositive_exact : atanP q11EdgeS001G018082P07AtanMagnitude = q11EdgeS001G018082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G018082P07AtanMagnitude q11EdgeS001G018082P07AtanReduced q11EdgeS001G018082P07AtanShifted q11EdgeS001G018082P07AtanPositive
    q11EdgeS001G018082P07AtanReduced_exact q11EdgeS001G018082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P07AtanMagnitude = N3.frac (799268306375261314787) (64261798231250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64261798231250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64261798231249999999 rfl
  have hInt7 : (1 : Int) * 64261798231250000000 < (799268306375261314787 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 735006508144011314786 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G018082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G018082P07AtanShifted.lo = N3.frac (196893273240865315510808311475700212702128261354200218439549999664148494048518270099770139900698431935397333171745717587970744675446242054240374314712014194921) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6fa82dadd20bc3b
  have hBridge24 : q11EdgeS001G018082P07AtanShifted.hi = N3.frac (196893273243099580726156891698731987139724442780374470366900528398504211089794974447028097217857827356588780066012663791345610512670076747218008857998577956631) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c3e70501bf101d6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (196893273243099580726156891698731987139724442780374470366900528398504211089794974447028097217857827356588780066012663791345610512670076747218008857998577956631 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (69772727030286839410293055743960960428731321767126188305604316808496171482633164969154977276946939035827347059345684428256877001808053147349662747461401023693458748448249989 : Int) * 100000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G018082P07AtanShifted.hi) = N3.frac (69772727030286839410293055743960960428731321767126188305604316808496171482633164969154977276946939035827347059345684428256877001808053147349662747461401023693458748448249989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (196893273240865315510808311475700212702128261354200218439549999664148494048518270099770139900698431935397333171745717587970744675446242054240374314712014194921 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (69772727030329454637565459576215660885410214457871203303148026455357474344048442598636333244611327799528986659182974166347330779003718635148715750712210831709758493541984123 : Int) * 200000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G018082P07AtanShifted.lo) = N3.frac (69772727030329454637565459576215660885410214457871203303148026455357474344048442598636333244611327799528986659182974166347330779003718635148715750712210831709758493541984123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G018082P07AtanPositive.lo = N3.frac (69772727030286839410293055743960960428731321767126188305604316808496171482633164969154977276946939035827347059345684428256877001808053147349662747461401023693458748448249989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_acb02ebf90f55ae9
  have hBridge46 : q11EdgeS001G018082P07AtanPositive.hi = N3.frac (69772727030329454637565459576215660885410214457871203303148026455357474344048442598636333244611327799528986659182974166347330779003718635148715750712210831709758493541984123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_077c94f39ad59dc6
  have hInt47 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (69772727030286839410293055743960960428731321767126188305604316808496171482633164969154977276946939035827347059345684428256877001808053147349662747461401023693458748448249989 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (69772727030286839410293055743960960428731321767126188305604316808496171482633164969154977276946939035827347059345684428256877001808053147349662747461401023693458748448249989 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G018082P07AtanShifted.hi) = q11EdgeS001G018082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (69772727030329454637565459576215660885410214457871203303148026455357474344048442598636333244611327799528986659182974166347330779003718635148715750712210831709758493541984123 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (69772727030329454637565459576215660885410214457871203303148026455357474344048442598636333244611327799528986659182974166347330779003718635148715750712210831709758493541984123 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G018082P07AtanShifted.lo) = q11EdgeS001G018082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G018082P07AtanValue_exact : atanI q11EdgeS001G018082P07AtanArgument = q11EdgeS001G018082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G018082P07AtanArgument q11EdgeS001G018082P07AtanMagnitude q11EdgeS001G018082P07AtanPositive q11EdgeS001G018082P07AtanValue
    q11EdgeS001G018082P07AtanMagnitude_exact q11EdgeS001G018082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P07AtanArgument = N3.frac (799268306375261314787) (64261798231250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64261798231250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64261798231249999999 rfl
  have hInt7 : (0 : Int) * 64261798231250000000 ≤ (799268306375261314787 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 799268306375261314787 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G018082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G018082P07AtanPositive.lo = N3.frac (69772727030286839410293055743960960428731321767126188305604316808496171482633164969154977276946939035827347059345684428256877001808053147349662747461401023693458748448249989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_acb02ebf90f55ae9
  have hBridge10 : q11EdgeS001G018082P07AtanPositive.hi = N3.frac (69772727030329454637565459576215660885410214457871203303148026455357474344048442598636333244611327799528986659182974166347330779003718635148715750712210831709758493541984123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_077c94f39ad59dc6
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1638896978589 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) ≤ (69772727030286839410293055743960960428731321767126188305604316808496171482633164969154977276946939035827347059345684428256877001808053147349662747461401023693458748448249989 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18061343753230097589244766166880952235490047090450528373882685989292382015560615461815898136947947771574718258591034286274091603893638719566558291759936949843059503964094464 rfl
  have hInt13 : (69772727030286839410293055743960960428731321767126188305604316808496171482633164969154977276946939035827347059345684428256877001808053147349662747461401023693458748448249989 : Int) * 1099511627776 < ((1638896978589 : Int)+1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 28748141939684731151943846497753715641207934167965298115728380574482331273026230673014864183312481675682961324433074729157715164712522401096039652768139850156940496035905535 rfl
  have hBridge14 : (rdn q11EdgeS001G018082P07AtanPositive.lo) = N3.frac (1638896978589) 1099511627776 := root129_rdn_cert (1638896978589 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1638896978591 : Int)-1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) < (69772727030329454637565459576215660885410214457871203303148026455357474344048442598636333244611327799528986659182974166347330779003718635148715750712210831709758493541984123 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18107795966640195014842304852546157701072075938851537414256857884356118232978075977348846262361497941516743347542467761736073776809312794503271949419646418188546876477800447 rfl
  have hInt17 : (69772727030329454637565459576215660885410214457871203303148026455357474344048442598636333244611327799528986659182974166347330779003718635148715750712210831709758493541984123 : Int) * 1099511627776 ≤ (1638896978591 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 28701689726274633726346307812088510175625905319564289075354208679418595055608770157481916057898931505740936235481641253695732991796848326159325995108430381811453123522199552 rfl
  have hBridge18 : (rup q11EdgeS001G018082P07AtanPositive.hi) = N3.frac (1638896978591) 1099511627776 := root129_rup_cert (1638896978591 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G018082P07AtanValue.lo = N3.frac (1638896978589) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G018082P07AtanValue.hi = N3.frac (1638896978591) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1638896978589 : Int) * 1099511627776 = (1638896978589 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G018082P07AtanPositive.lo) = q11EdgeS001G018082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1638896978591 : Int) * 1099511627776 = (1638896978591 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G018082P07AtanPositive.hi) = q11EdgeS001G018082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G018082P07 : EV := ⟨⟨((-444134407929 : Rat) / 549755813888), ((-888268815855 : Rat) / 1099511627776)⟩, ⟨((4246054249 : Rat) / 17179869184), ((543494943875 : Rat) / 2199023255552)⟩, ⟨((1638896978589 : Rat) / 1099511627776), ((1638896978591 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G018082P07AtU_exact : edge q11EdgeS001G018082P07U q11EdgeS001G018082Y = q11EdgeS001G018082P07 := by
  refine q11Edge082_exact q11EdgeS001G018082P07U q11EdgeS001G018082Y q11EdgeS001G018082P07LogArgument q11EdgeS001G018082P07AtanArgument q11EdgeS001G018082P07LogValue q11EdgeS001G018082P07AtanValue q11EdgeS001G018082P07
    q11EdgeS001G018082P07LogArgument_exact q11EdgeS001G018082P07AtanArgument_exact q11EdgeS001G018082P07LogValue_exact q11EdgeS001G018082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P07U = N3.frac (799268306375261314787) (626259954222662080625) := rfl
  have hBridge5 : q11EdgeS001G018082Y = N3.frac (102818877170000000) (1002015926756259329) := rfl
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
  have hInt17 : 0 < (626259954222662080625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 626259954222662080624 rfl
  have hInt18 : (0 : Int) * 626259954222662080625 ≤ (799268306375261314787 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 799268306375261314787 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G018082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002015926756259329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002015926756259328 rfl
  have hInt22 : (0 : Int) * 1002015926756259329 ≤ (102818877170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102818877170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G018082P07LogValue.lo = N3.frac (4246054249) (8589934592) := rfl
  have hBridge25 : q11EdgeS001G018082P07LogValue.hi = N3.frac (543494943875) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4246054249 : Int) * (17179869184 : Int) = (4246054249 : Int) * 2 * 8589934592 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P07LogValue.lo) = N3.frac (4246054249) (17179869184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (543494943875 : Int) * (2199023255552 : Int) = (543494943875 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P07LogValue.hi) = N3.frac (543494943875) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G018082P07AtanValue.lo = N3.frac (1638896978589) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G018082P07AtanValue.hi = N3.frac (1638896978591) (1099511627776) := rfl
  have hInt38 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4246054249 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (-12933814935 : Int) * 17179869184 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P07LogValue.lo) - (1 : Rat)) = N3.frac (-12933814935) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (626259954222662080625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2151812817744632590674952192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (799268306375261314787 : Int) * (-12933814935 : Int) * (2151812817744632590674952192000 : Int) = (-2067517671613702101543967388769 : Int) * 626259954222662080625 * 17179869184 := rfl
  have hBridge47 : (q11EdgeS001G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P07LogValue.lo) - (1 : Rat))) = N3.frac (-2067517671613702101543967388769) (2151812817744632590674952192000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8607251270978530362699808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (102818877170000000 : Int) * (1638896978589 : Int) * (8607251270978530362699808768 : Int) = (1316480836998644616508828125 : Int) * 1002015926756259329 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G018082Y * q11EdgeS001G018082P07AtanValue.lo) = N3.frac (1316480836998644616508828125) (8607251270978530362699808768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2151812817744632590674952192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8607251270978530362699808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2151812817744632590674952192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2067517671613702101543967388769 : Int) * 8607251270978530362699808768 + (1316480836998644616508828125 : Int) * 2151812817744632590674952192000) * (2151812817744632590674952192000 : Int) = (-1738397462364040947416760357519 : Int) * 2151812817744632590674952192000 * 8607251270978530362699808768 := rfl
  have hBridge57 : ((q11EdgeS001G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P07AtanValue.lo)) = N3.frac (-1738397462364040947416760357519) (2151812817744632590674952192000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((543494943875 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1655528311677 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1655528311677) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (626259954222662080625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1377160203356564858031969402880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (799268306375261314787 : Int) * (-1655528311677 : Int) * (1377160203356564858031969402880000 : Int) = (-1323211309830371540069013344867799 : Int) * 626259954222662080625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P07LogValue.hi) - (1 : Rat))) = N3.frac (-1323211309830371540069013344867799) (1377160203356564858031969402880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8607251270978530362699808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (102818877170000000 : Int) * (1638896978591 : Int) * (8607251270978530362699808768 : Int) = (1316480837000251161464609375 : Int) * 1002015926756259329 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G018082Y * q11EdgeS001G018082P07AtanValue.hi) = N3.frac (1316480837000251161464609375) (8607251270978530362699808768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1377160203356564858031969402880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8607251270978530362699808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1377160203356564858031969402880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1323211309830371540069013344867799 : Int) * 8607251270978530362699808768 + (1316480837000251161464609375 : Int) * 1377160203356564858031969402880000) * (1377160203356564858031969402880000 : Int) = (-1112574375910331354234675844867799 : Int) * 1377160203356564858031969402880000 * 8607251270978530362699808768 := rfl
  have hBridge77 : ((q11EdgeS001G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P07AtanValue.hi)) = N3.frac (-1112574375910331354234675844867799) (1377160203356564858031969402880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2151812817744632590674952192000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-888268815858 : Int) * 2151812817744632590674952192000 ≤ (-1738397462364040947416760357519 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 536802370795193608378049888256 rfl
  have hInt80 : (-1738397462364040947416760357519 : Int) * 1099511627776 < ((-888268815858 : Int)+1) * 2151812817744632590674952192000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1615010446949438982296902303743 rfl
  have hBridge81 : (rdn ((q11EdgeS001G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P07AtanValue.lo))) = N3.frac (-888268815858) 1099511627776 := root129_rdn_cert (-888268815858 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1377160203356564858031969402880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-888268815855 : Int)-1) * 1377160203356564858031969402880000 < (-1112574375910331354234675844867799 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 508273877821303193539262048894975 rfl
  have hInt84 : (-1112574375910331354234675844867799 : Int) * 1099511627776 ≤ (-888268815855 : Int) * 1377160203356564858031969402880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 868886325535261664492707353985024 rfl
  have hBridge85 : (rup ((q11EdgeS001G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P07AtanValue.hi))) = N3.frac (-888268815855) 1099511627776 := root129_rup_cert (-888268815855 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G018082P07.g.lo = N3.frac (-444134407929) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-888268815858 : Int) * 549755813888 = (-444134407929 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P07AtanValue.lo))) = q11EdgeS001G018082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G018082P07.g.hi = N3.frac (-888268815855) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-888268815855 : Int) * 1099511627776 = (-888268815855 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P07AtanValue.hi))) = q11EdgeS001G018082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G018082P07.l.lo = N3.frac (4246054249) (17179869184) := rfl
  have hInt97 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4246054249 : Int) * 17179869184 = (4246054249 : Int) * 17179869184 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P07LogValue.lo) = q11EdgeS001G018082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G018082P07.l.hi = N3.frac (543494943875) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (543494943875 : Int) * 2199023255552 = (543494943875 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P07LogValue.hi) = q11EdgeS001G018082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G018082P07.a.lo = N3.frac (1638896978589) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1638896978589 : Int) * 1099511627776 = (1638896978589 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G018082P07AtanValue.lo = q11EdgeS001G018082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G018082P07.a.hi = N3.frac (1638896978591) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1638896978591 : Int) * 1099511627776 = (1638896978591 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G018082P07AtanValue.hi = q11EdgeS001G018082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G018082P07_exact : edge (q11EdgeS001G018082X - pinnedEdge 7) q11EdgeS001G018082Y = q11EdgeS001G018082P07 := by
  rw [q11EdgeS001G018082P07U_exact]
  exact q11EdgeS001G018082P07AtU_exact

end Li2Lean.P0.Q11Data
end
