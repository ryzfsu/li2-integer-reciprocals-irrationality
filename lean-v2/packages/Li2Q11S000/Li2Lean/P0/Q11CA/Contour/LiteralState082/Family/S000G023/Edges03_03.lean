/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G023.Coordinates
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
def q11EdgeS000G023082P03U : Rat := ((556608782116433704839 : Rat) / 312601545257438461250)
def q11EdgeS000G023082P03LogArgument : Rat := ((309979746793056142607274962318535372015921 : Rat) / 97719726097338346524619823830767751562500)
def q11EdgeS000G023082P03AtanArgument : Rat := ((185536260705477901613 : Rat) / 4300005993750000000)
theorem q11EdgeS000G023082P03U_exact : q11EdgeS000G023082X - pinnedEdge 3 = q11EdgeS000G023082P03U := by
  have hBridge1 : q11EdgeS000G023082X = N3.frac (3007938991609330972481) (1250406181029753845000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312601545257438461250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007938991609330972481 : Int) * 32 - (20 : Int) * 1250406181029753845000) * (312601545257438461250 : Int) = (556608782116433704839 : Int) * 1250406181029753845000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G023082X - pinnedEdge 3) = N3.frac (556608782116433704839) (312601545257438461250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G023082P03U = N3.frac (556608782116433704839) (312601545257438461250) := rfl
  have hInt9 : (312601545257438461250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312601545257438461250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (556608782116433704839 : Int) * 312601545257438461250 = (556608782116433704839 : Int) * 312601545257438461250 := rfl
  have hBridge12 : (q11EdgeS000G023082X - pinnedEdge 3) = q11EdgeS000G023082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G023082P03LogArgument_exact : q11EdgeS000G023082P03U ^ 2 + q11EdgeS000G023082Y ^ 2 = q11EdgeS000G023082P03LogArgument := by
  have hBridge1 : q11EdgeS000G023082P03U = N3.frac (556608782116433704839) (312601545257438461250) := rfl
  have hInt2 : (312601545257438461250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312601545257438461250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97719726097338346524619823830767751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (556608782116433704839 : Int) * (556608782116433704839 : Int) * (97719726097338346524619823830767751562500 : Int) = (309813336329139569281923399818535372015921 : Int) * 312601545257438461250 * 312601545257438461250 := rfl
  have hBridge6 : (q11EdgeS000G023082P03U * q11EdgeS000G023082P03U) = N3.frac (309813336329139569281923399818535372015921) (97719726097338346524619823830767751562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P03U ^ 2) = (q11EdgeS000G023082P03U * q11EdgeS000G023082P03U) := pow_two q11EdgeS000G023082P03U
  have hBridge8 : (q11EdgeS000G023082P03U ^ 2) = N3.frac (309813336329139569281923399818535372015921) (97719726097338346524619823830767751562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082Y = N3.frac (10320014385000000) (250081236205950769) := rfl
  have hInt10 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62540624702296541775756687251691361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10320014385000000 : Int) * (10320014385000000 : Int) * (62540624702296541775756687251691361 : Int) = (106502696906606928225000000000000 : Int) * 250081236205950769 * 250081236205950769 := rfl
  have hBridge14 : (q11EdgeS000G023082Y * q11EdgeS000G023082Y) = N3.frac (106502696906606928225000000000000) (62540624702296541775756687251691361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G023082Y ^ 2) = (q11EdgeS000G023082Y * q11EdgeS000G023082Y) := pow_two q11EdgeS000G023082Y
  have hBridge16 : (q11EdgeS000G023082Y ^ 2) = N3.frac (106502696906606928225000000000000) (62540624702296541775756687251691361) := hBridge15.trans hBridge14
  have hInt17 : (97719726097338346524619823830767751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62540624702296541775756687251691361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97719726097338346524619823830767751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((309813336329139569281923399818535372015921 : Int) * 62540624702296541775756687251691361 + (106502696906606928225000000000000 : Int) * 97719726097338346524619823830767751562500) * (97719726097338346524619823830767751562500 : Int) = (309979746793056142607274962318535372015921 : Int) * 97719726097338346524619823830767751562500 * 62540624702296541775756687251691361 := rfl
  have hBridge21 : ((q11EdgeS000G023082P03U ^ 2) + (q11EdgeS000G023082Y ^ 2)) = N3.frac (309979746793056142607274962318535372015921) (97719726097338346524619823830767751562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G023082P03LogArgument = N3.frac (309979746793056142607274962318535372015921) (97719726097338346524619823830767751562500) := rfl
  have hInt23 : (97719726097338346524619823830767751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97719726097338346524619823830767751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (309979746793056142607274962318535372015921 : Int) * 97719726097338346524619823830767751562500 = (309979746793056142607274962318535372015921 : Int) * 97719726097338346524619823830767751562500 := rfl
  have hBridge26 : ((q11EdgeS000G023082P03U ^ 2) + (q11EdgeS000G023082Y ^ 2)) = q11EdgeS000G023082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G023082P03AtanArgument_exact : q11EdgeS000G023082P03U / q11EdgeS000G023082Y = q11EdgeS000G023082P03AtanArgument := by
  have hBridge1 : q11EdgeS000G023082P03U = N3.frac (556608782116433704839) (312601545257438461250) := rfl
  have hBridge2 : q11EdgeS000G023082Y = N3.frac (10320014385000000) (250081236205950769) := rfl
  have hInt3 : (312601545257438461250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4300005993750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10320014385000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (556608782116433704839 : Int) * 250081236205950769 * (4300005993750000000 : Int) = (185536260705477901613 : Int) * 312601545257438461250 * (10320014385000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G023082P03U / q11EdgeS000G023082Y) = N3.frac (185536260705477901613) (4300005993750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G023082P03AtanArgument = N3.frac (185536260705477901613) (4300005993750000000) := rfl
  have hInt10 : (4300005993750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4300005993750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (185536260705477901613 : Int) * 4300005993750000000 = (185536260705477901613 : Int) * 4300005993750000000 := rfl
  have hBridge13 : (q11EdgeS000G023082P03U / q11EdgeS000G023082Y) = q11EdgeS000G023082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G023082P03LogK : Int := 2
def q11EdgeS000G023082P03LogDown : Rat := ((871948657619 : Rat) / 1099511627776)
def q11EdgeS000G023082P03LogUp : Rat := ((217987164405 : Rat) / 274877906944)
def q11EdgeS000G023082P03LogY : Rat := ((-227562970157 : Rat) / 1971460285395)
theorem q11EdgeS000G023082P03LogK_exact : logRed q11EdgeS000G023082P03LogArgument = q11EdgeS000G023082P03LogK := by
  have hBridge1 : q11EdgeS000G023082P03LogArgument = N3.frac (309979746793056142607274962318535372015921) (97719726097338346524619823830767751562500) := rfl
  have hInt2 : (97719726097338346524619823830767751562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-40694270424540141024802357654391228997519 : Int) * 309979746793056142607274962318535372015921 + (129087546045329045660673224098099522156120 : Int) * 97719726097338346524619823830767751562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G023082P03LogArgument.num = (309979746793056142607274962318535372015921 : Int) ∧ q11EdgeS000G023082P03LogArgument.den = (97719726097338346524619823830767751562500 : Nat) := N3.canonical hInt2 (-40694270424540141024802357654391228997519) (129087546045329045660673224098099522156120) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 309979746793056142607274962318535372015921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (309979746793056142607274962318535372015921 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 309979746793056142607274962318535372015921 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97719726097338346524619823830767751562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97719726097338346524619823830767751562500 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97719726097338346524619823830767751562500 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (97719726097338346524619823830767751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (195439452194676693049239647661535503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (309979746793056142607274962318535372015921 : Int) * 1 * (195439452194676693049239647661535503125000 : Int) = (309979746793056142607274962318535372015921 : Int) * 97719726097338346524619823830767751562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G023082P03LogArgument / pow2z (1 : Int)) = N3.frac (309979746793056142607274962318535372015921) (195439452194676693049239647661535503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (195439452194676693049239647661535503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195439452194676693049239647661535503124999 rfl
  have hInt41 : (4 : Int) * 195439452194676693049239647661535503125000 < (309979746793056142607274962318535372015921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148181431600461655624866296309464103547762 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G023082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G023082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G023082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 309979746793056142607274962318535372015921 : Int) - (Nat.log2 97719726097338346524619823830767751562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G023082P03LogArgument (1) he hBridge42
theorem q11EdgeS000G023082P03LogDown_exact : rdn (q11EdgeS000G023082P03LogArgument / pow2z q11EdgeS000G023082P03LogK) = q11EdgeS000G023082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G023082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G023082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G023082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P03LogArgument = N3.frac (309979746793056142607274962318535372015921) (97719726097338346524619823830767751562500) := rfl
  have hInt10 : (97719726097338346524619823830767751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390878904389353386098479295323071006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (309979746793056142607274962318535372015921 : Int) * 1 * (390878904389353386098479295323071006250000 : Int) = (309979746793056142607274962318535372015921 : Int) * 97719726097338346524619823830767751562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P03LogArgument / pow2z q11EdgeS000G023082P03LogK) = N3.frac (309979746793056142607274962318535372015921) (390878904389353386098479295323071006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (390878904389353386098479295323071006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (871948657619 : Int) * 390878904389353386098479295323071006250000 ≤ (309979746793056142607274962318535372015921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143343247899245224245061081151958179071696 rfl
  have hInt18 : (309979746793056142607274962318535372015921 : Int) * 1099511627776 < ((871948657619 : Int)+1) * 390878904389353386098479295323071006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247535656490108161853418214171112827178303 rfl
  have hBridge19 : (rdn (q11EdgeS000G023082P03LogArgument / pow2z q11EdgeS000G023082P03LogK)) = N3.frac (871948657619) 1099511627776 := root129_rdn_cert (871948657619 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G023082P03LogDown = N3.frac (871948657619) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871948657619 : Int) * 1099511627776 = (871948657619 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G023082P03LogArgument / pow2z q11EdgeS000G023082P03LogK)) = q11EdgeS000G023082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G023082P03LogUp_exact : rup (q11EdgeS000G023082P03LogArgument / pow2z q11EdgeS000G023082P03LogK) = q11EdgeS000G023082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G023082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G023082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G023082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P03LogArgument = N3.frac (309979746793056142607274962318535372015921) (97719726097338346524619823830767751562500) := rfl
  have hInt10 : (97719726097338346524619823830767751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390878904389353386098479295323071006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (309979746793056142607274962318535372015921 : Int) * 1 * (390878904389353386098479295323071006250000 : Int) = (309979746793056142607274962318535372015921 : Int) * 97719726097338346524619823830767751562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P03LogArgument / pow2z q11EdgeS000G023082P03LogK) = N3.frac (309979746793056142607274962318535372015921) (390878904389353386098479295323071006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (390878904389353386098479295323071006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((871948657620 : Int)-1) * 390878904389353386098479295323071006250000 < (309979746793056142607274962318535372015921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143343247899245224245061081151958179071695 rfl
  have hInt18 : (309979746793056142607274962318535372015921 : Int) * 1099511627776 ≤ (871948657620 : Int) * 390878904389353386098479295323071006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 247535656490108161853418214171112827178304 rfl
  have hBridge19 : (rup (q11EdgeS000G023082P03LogArgument / pow2z q11EdgeS000G023082P03LogK)) = N3.frac (871948657620) 1099511627776 := root129_rup_cert (871948657620 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G023082P03LogUp = N3.frac (217987164405) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871948657620 : Int) * 274877906944 = (217987164405 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G023082P03LogArgument / pow2z q11EdgeS000G023082P03LogK)) = q11EdgeS000G023082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G023082P03LogY_exact : logCoordinate q11EdgeS000G023082P03LogDown = q11EdgeS000G023082P03LogY := by
  have hBridge1 : q11EdgeS000G023082P03LogDown = N3.frac (871948657619) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((871948657619 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-227562970157 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G023082P03LogDown - (1 : Rat)) = N3.frac (-227562970157) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((871948657619 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1971460285395 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G023082P03LogDown + (1 : Rat)) = N3.frac (1971460285395) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1971460285395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1971460285395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-227562970157 : Int) * 1099511627776 * (1971460285395 : Int) = (-227562970157 : Int) * 1099511627776 * (1971460285395 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G023082P03LogDown - (1 : Rat)) / (q11EdgeS000G023082P03LogDown + (1 : Rat))) = N3.frac (-227562970157) (1971460285395) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G023082P03LogDown = ((q11EdgeS000G023082P03LogDown - (1 : Rat)) / (q11EdgeS000G023082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G023082P03LogDown = N3.frac (-227562970157) (1971460285395) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G023082P03LogY = N3.frac (-227562970157) (1971460285395) := rfl
  have hInt23 : (1971460285395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1971460285395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-227562970157 : Int) * 1971460285395 = (-227562970157 : Int) * 1971460285395 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G023082P03LogDown = q11EdgeS000G023082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G023082P03LogH0 : Rat := ((7621993681505815430207093027830723658988515667525809539769719179194129272861070457686140028697739006962952000993765879287452 : Rat) / 7588021331360630372712987882459900785694708440007589822513031952364372555961969015618322504474533176680844587275547392578125)
def q11EdgeS000G023082P03LogH1 : Rat := ((656028043143363353937473244148754391566969092534023501467989787839216911918951236283963035618037623 : Rat) / 1952326627626406153880625845408949263495632722975760029027858789364441192806910664376898854739453125)
def q11EdgeS000G023082P03LogH2 : Rat := ((101429182152748413460341567964307497379345890794291951147886767786064163552 : Rat) / 502315306519523251490240266732580067873411790752831836441750301799203328125)
def q11EdgeS000G023082P03LogH3 : Rat := ((18656418151771836311441669002580696062147425759023 : Rat) / 129241011003659908458713119461555458117531516683125)
def q11EdgeS000G023082P03LogH4 : Rat := ((533571313262557585269236 : Rat) / 4750356913976342594818475)
def q11EdgeS000G023082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G023082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G023082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G023082P03LogP1 : Rat := ((51784905386675672604649 : Rat) / 3886655656889734850306025)
def q11EdgeS000G023082P03LogP2 : Rat := ((2681676425906951092803777830947701163856413201 : Rat) / 15106092195232976313356078898103884715036151300625)
def q11EdgeS000G023082P03LogP3 : Rat := ((138870359993270036876091311145979992971809997348588152030962457571449 : Rat) / 58712178684100120304054057150561306634554624893188136726957827483023765625)
def q11EdgeS000G023082P03LogP4 : Rat := ((7191388453265079354222316605118138065770487464782453888544432948541067802925949096847066401 : Rat) / 228194021410878641362670553359487576252736292295868055340918559795843775782625921810286879125390625)
def q11EdgeS000G023082P03LogP5 : Rat := ((372405370651164041303445004581482570644792634106110721827545214774246758263640646211424172336981582294778324298249 : Rat) / 886911584185008744862557025222585806120160726754133875358666072354277311735814560267076656367153228443215601110128916015625)
def q11EdgeS000G023082P03LogP6 : Rat := ((19284976884660415196437443947077679151670945637436223600754559418985820698760175931645538856842968232422355684684303523359779506939959601 : Rat) / 3447119925833700534219046450113090528901669716732217055556360995608152422743336694037072278785960567544546747282820663426993329526551908554931640625)
theorem q11EdgeS000G023082P03LogH6_exact : hsum (q11EdgeS000G023082P03LogY ^ 2) 6 0 = q11EdgeS000G023082P03LogH6 := by
  have hBridge1 : q11EdgeS000G023082P03LogY = N3.frac (-227562970157) (1971460285395) := rfl
  have hInt2 : (1971460285395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971460285395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3886655656889734850306025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227562970157 : Int) * (-227562970157 : Int) * (3886655656889734850306025 : Int) = (51784905386675672604649 : Int) * 1971460285395 * 1971460285395 := rfl
  have hBridge6 : (q11EdgeS000G023082P03LogY * q11EdgeS000G023082P03LogY) = N3.frac (51784905386675672604649) (3886655656889734850306025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P03LogY ^ 2) = (q11EdgeS000G023082P03LogY * q11EdgeS000G023082P03LogY) := pow_two q11EdgeS000G023082P03LogY
  have hBridge8 : (q11EdgeS000G023082P03LogY ^ 2) = N3.frac (51784905386675672604649) (3886655656889734850306025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G023082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G023082P03LogH5_exact : hsum (q11EdgeS000G023082P03LogY ^ 2) 5 1 = q11EdgeS000G023082P03LogH5 := by
  have hBridge1 : q11EdgeS000G023082P03LogY = N3.frac (-227562970157) (1971460285395) := rfl
  have hInt2 : (1971460285395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971460285395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3886655656889734850306025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227562970157 : Int) * (-227562970157 : Int) * (3886655656889734850306025 : Int) = (51784905386675672604649 : Int) * 1971460285395 * 1971460285395 := rfl
  have hBridge6 : (q11EdgeS000G023082P03LogY * q11EdgeS000G023082P03LogY) = N3.frac (51784905386675672604649) (3886655656889734850306025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P03LogY ^ 2) = (q11EdgeS000G023082P03LogY * q11EdgeS000G023082P03LogY) := pow_two q11EdgeS000G023082P03LogY
  have hBridge8 : (q11EdgeS000G023082P03LogY ^ 2) = N3.frac (51784905386675672604649) (3886655656889734850306025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3886655656889734850306025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51784905386675672604649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3886655656889734850306025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G023082P03LogY ^ 2) * q11EdgeS000G023082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G023082P03LogY ^ 2) * q11EdgeS000G023082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G023082P03LogY ^ 2) * q11EdgeS000G023082P03LogH6)) = q11EdgeS000G023082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P03LogY ^ 2) 5 0 q11EdgeS000G023082P03LogH6 q11EdgeS000G023082P03LogH5 q11EdgeS000G023082P03LogH6_exact hBridge32
theorem q11EdgeS000G023082P03LogH4_exact : hsum (q11EdgeS000G023082P03LogY ^ 2) 4 2 = q11EdgeS000G023082P03LogH4 := by
  have hBridge1 : q11EdgeS000G023082P03LogY = N3.frac (-227562970157) (1971460285395) := rfl
  have hInt2 : (1971460285395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971460285395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3886655656889734850306025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227562970157 : Int) * (-227562970157 : Int) * (3886655656889734850306025 : Int) = (51784905386675672604649 : Int) * 1971460285395 * 1971460285395 := rfl
  have hBridge6 : (q11EdgeS000G023082P03LogY * q11EdgeS000G023082P03LogY) = N3.frac (51784905386675672604649) (3886655656889734850306025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P03LogY ^ 2) = (q11EdgeS000G023082P03LogY * q11EdgeS000G023082P03LogY) := pow_two q11EdgeS000G023082P03LogY
  have hBridge8 : (q11EdgeS000G023082P03LogY ^ 2) = N3.frac (51784905386675672604649) (3886655656889734850306025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P03LogH4 = N3.frac (533571313262557585269236) (4750356913976342594818475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3886655656889734850306025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42753212225787083353366275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51784905386675672604649 : Int) * (1 : Int) * (42753212225787083353366275 : Int) = (51784905386675672604649 : Int) * 3886655656889734850306025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G023082P03LogY ^ 2) * q11EdgeS000G023082P03LogH5) = N3.frac (51784905386675672604649) (42753212225787083353366275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42753212225787083353366275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4750356913976342594818475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42753212225787083353366275 + (51784905386675672604649 : Int) * 9) * (4750356913976342594818475 : Int) = (533571313262557585269236 : Int) * 9 * 42753212225787083353366275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G023082P03LogY ^ 2) * q11EdgeS000G023082P03LogH5)) = N3.frac (533571313262557585269236) (4750356913976342594818475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4750356913976342594818475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4750356913976342594818475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (533571313262557585269236 : Int) * 4750356913976342594818475 = (533571313262557585269236 : Int) * 4750356913976342594818475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G023082P03LogY ^ 2) * q11EdgeS000G023082P03LogH5)) = q11EdgeS000G023082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P03LogY ^ 2) 4 1 q11EdgeS000G023082P03LogH5 q11EdgeS000G023082P03LogH4 q11EdgeS000G023082P03LogH5_exact hBridge32
theorem q11EdgeS000G023082P03LogH3_exact : hsum (q11EdgeS000G023082P03LogY ^ 2) 3 3 = q11EdgeS000G023082P03LogH3 := by
  have hBridge1 : q11EdgeS000G023082P03LogY = N3.frac (-227562970157) (1971460285395) := rfl
  have hInt2 : (1971460285395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971460285395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3886655656889734850306025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227562970157 : Int) * (-227562970157 : Int) * (3886655656889734850306025 : Int) = (51784905386675672604649 : Int) * 1971460285395 * 1971460285395 := rfl
  have hBridge6 : (q11EdgeS000G023082P03LogY * q11EdgeS000G023082P03LogY) = N3.frac (51784905386675672604649) (3886655656889734850306025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P03LogY ^ 2) = (q11EdgeS000G023082P03LogY * q11EdgeS000G023082P03LogY) := pow_two q11EdgeS000G023082P03LogY
  have hBridge8 : (q11EdgeS000G023082P03LogY ^ 2) = N3.frac (51784905386675672604649) (3886655656889734850306025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P03LogH3 = N3.frac (18656418151771836311441669002580696062147425759023) (129241011003659908458713119461555458117531516683125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P03LogH4 = N3.frac (533571313262557585269236) (4750356913976342594818475) := rfl
  have hInt19 : (3886655656889734850306025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4750356913976342594818475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18463001571951415494101874208793636873933073811875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51784905386675672604649 : Int) * (533571313262557585269236 : Int) * (18463001571951415494101874208793636873933073811875 : Int) = (27630939974345831048542113398151312602050278164 : Int) * 3886655656889734850306025 * 4750356913976342594818475 := rfl
  have hBridge23 : ((q11EdgeS000G023082P03LogY ^ 2) * q11EdgeS000G023082P03LogH4) = N3.frac (27630939974345831048542113398151312602050278164) (18463001571951415494101874208793636873933073811875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18463001571951415494101874208793636873933073811875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (129241011003659908458713119461555458117531516683125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18463001571951415494101874208793636873933073811875 + (27630939974345831048542113398151312602050278164 : Int) * 7) * (129241011003659908458713119461555458117531516683125 : Int) = (18656418151771836311441669002580696062147425759023 : Int) * 7 * 18463001571951415494101874208793636873933073811875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G023082P03LogY ^ 2) * q11EdgeS000G023082P03LogH4)) = N3.frac (18656418151771836311441669002580696062147425759023) (129241011003659908458713119461555458117531516683125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (129241011003659908458713119461555458117531516683125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (129241011003659908458713119461555458117531516683125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18656418151771836311441669002580696062147425759023 : Int) * 129241011003659908458713119461555458117531516683125 = (18656418151771836311441669002580696062147425759023 : Int) * 129241011003659908458713119461555458117531516683125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G023082P03LogY ^ 2) * q11EdgeS000G023082P03LogH4)) = q11EdgeS000G023082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P03LogY ^ 2) 3 2 q11EdgeS000G023082P03LogH4 q11EdgeS000G023082P03LogH3 q11EdgeS000G023082P03LogH4_exact hBridge32
theorem q11EdgeS000G023082P03LogH2_exact : hsum (q11EdgeS000G023082P03LogY ^ 2) 2 4 = q11EdgeS000G023082P03LogH2 := by
  have hBridge1 : q11EdgeS000G023082P03LogY = N3.frac (-227562970157) (1971460285395) := rfl
  have hInt2 : (1971460285395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971460285395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3886655656889734850306025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227562970157 : Int) * (-227562970157 : Int) * (3886655656889734850306025 : Int) = (51784905386675672604649 : Int) * 1971460285395 * 1971460285395 := rfl
  have hBridge6 : (q11EdgeS000G023082P03LogY * q11EdgeS000G023082P03LogY) = N3.frac (51784905386675672604649) (3886655656889734850306025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P03LogY ^ 2) = (q11EdgeS000G023082P03LogY * q11EdgeS000G023082P03LogY) := pow_two q11EdgeS000G023082P03LogY
  have hBridge8 : (q11EdgeS000G023082P03LogY ^ 2) = N3.frac (51784905386675672604649) (3886655656889734850306025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P03LogH2 = N3.frac (101429182152748413460341567964307497379345890794291951147886767786064163552) (502315306519523251490240266732580067873411790752831836441750301799203328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P03LogH3 = N3.frac (18656418151771836311441669002580696062147425759023) (129241011003659908458713119461555458117531516683125) := rfl
  have hInt19 : (3886655656889734850306025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (129241011003659908458713119461555458117531516683125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (502315306519523251490240266732580067873411790752831836441750301799203328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51784905386675672604649 : Int) * (18656418151771836311441669002580696062147425759023 : Int) * (502315306519523251490240266732580067873411790752831836441750301799203328125 : Int) = (966120848843763162293514617791483804663532643725583859536707426223497927 : Int) * 3886655656889734850306025 * 129241011003659908458713119461555458117531516683125 := rfl
  have hBridge23 : ((q11EdgeS000G023082P03LogY ^ 2) * q11EdgeS000G023082P03LogH3) = N3.frac (966120848843763162293514617791483804663532643725583859536707426223497927) (502315306519523251490240266732580067873411790752831836441750301799203328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (502315306519523251490240266732580067873411790752831836441750301799203328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (502315306519523251490240266732580067873411790752831836441750301799203328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 502315306519523251490240266732580067873411790752831836441750301799203328125 + (966120848843763162293514617791483804663532643725583859536707426223497927 : Int) * 5) * (502315306519523251490240266732580067873411790752831836441750301799203328125 : Int) = (101429182152748413460341567964307497379345890794291951147886767786064163552 : Int) * 5 * 502315306519523251490240266732580067873411790752831836441750301799203328125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G023082P03LogY ^ 2) * q11EdgeS000G023082P03LogH3)) = N3.frac (101429182152748413460341567964307497379345890794291951147886767786064163552) (502315306519523251490240266732580067873411790752831836441750301799203328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (502315306519523251490240266732580067873411790752831836441750301799203328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (502315306519523251490240266732580067873411790752831836441750301799203328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (101429182152748413460341567964307497379345890794291951147886767786064163552 : Int) * 502315306519523251490240266732580067873411790752831836441750301799203328125 = (101429182152748413460341567964307497379345890794291951147886767786064163552 : Int) * 502315306519523251490240266732580067873411790752831836441750301799203328125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G023082P03LogY ^ 2) * q11EdgeS000G023082P03LogH3)) = q11EdgeS000G023082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P03LogY ^ 2) 2 3 q11EdgeS000G023082P03LogH3 q11EdgeS000G023082P03LogH2 q11EdgeS000G023082P03LogH3_exact hBridge32
theorem q11EdgeS000G023082P03LogH1_exact : hsum (q11EdgeS000G023082P03LogY ^ 2) 1 5 = q11EdgeS000G023082P03LogH1 := by
  have hBridge1 : q11EdgeS000G023082P03LogY = N3.frac (-227562970157) (1971460285395) := rfl
  have hInt2 : (1971460285395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971460285395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3886655656889734850306025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227562970157 : Int) * (-227562970157 : Int) * (3886655656889734850306025 : Int) = (51784905386675672604649 : Int) * 1971460285395 * 1971460285395 := rfl
  have hBridge6 : (q11EdgeS000G023082P03LogY * q11EdgeS000G023082P03LogY) = N3.frac (51784905386675672604649) (3886655656889734850306025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P03LogY ^ 2) = (q11EdgeS000G023082P03LogY * q11EdgeS000G023082P03LogY) := pow_two q11EdgeS000G023082P03LogY
  have hBridge8 : (q11EdgeS000G023082P03LogY ^ 2) = N3.frac (51784905386675672604649) (3886655656889734850306025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P03LogH1 = N3.frac (656028043143363353937473244148754391566969092534023501467989787839216911918951236283963035618037623) (1952326627626406153880625845408949263495632722975760029027858789364441192806910664376898854739453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P03LogH2 = N3.frac (101429182152748413460341567964307497379345890794291951147886767786064163552) (502315306519523251490240266732580067873411790752831836441750301799203328125) := rfl
  have hInt19 : (3886655656889734850306025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (502315306519523251490240266732580067873411790752831836441750301799203328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1952326627626406153880625845408949263495632722975760029027858789364441192806910664376898854739453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51784905386675672604649 : Int) * (101429182152748413460341567964307497379345890794291951147886767786064163552 : Int) * (1952326627626406153880625845408949263495632722975760029027858789364441192806910664376898854739453125 : Int) = (5252500601227969310597962345771303735091518208770158458703524717736514316647681491663417371553248 : Int) * 3886655656889734850306025 * 502315306519523251490240266732580067873411790752831836441750301799203328125 := rfl
  have hBridge23 : ((q11EdgeS000G023082P03LogY ^ 2) * q11EdgeS000G023082P03LogH2) = N3.frac (5252500601227969310597962345771303735091518208770158458703524717736514316647681491663417371553248) (1952326627626406153880625845408949263495632722975760029027858789364441192806910664376898854739453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1952326627626406153880625845408949263495632722975760029027858789364441192806910664376898854739453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1952326627626406153880625845408949263495632722975760029027858789364441192806910664376898854739453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1952326627626406153880625845408949263495632722975760029027858789364441192806910664376898854739453125 + (5252500601227969310597962345771303735091518208770158458703524717736514316647681491663417371553248 : Int) * 3) * (1952326627626406153880625845408949263495632722975760029027858789364441192806910664376898854739453125 : Int) = (656028043143363353937473244148754391566969092534023501467989787839216911918951236283963035618037623 : Int) * 3 * 1952326627626406153880625845408949263495632722975760029027858789364441192806910664376898854739453125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G023082P03LogY ^ 2) * q11EdgeS000G023082P03LogH2)) = N3.frac (656028043143363353937473244148754391566969092534023501467989787839216911918951236283963035618037623) (1952326627626406153880625845408949263495632722975760029027858789364441192806910664376898854739453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1952326627626406153880625845408949263495632722975760029027858789364441192806910664376898854739453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1952326627626406153880625845408949263495632722975760029027858789364441192806910664376898854739453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (656028043143363353937473244148754391566969092534023501467989787839216911918951236283963035618037623 : Int) * 1952326627626406153880625845408949263495632722975760029027858789364441192806910664376898854739453125 = (656028043143363353937473244148754391566969092534023501467989787839216911918951236283963035618037623 : Int) * 1952326627626406153880625845408949263495632722975760029027858789364441192806910664376898854739453125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G023082P03LogY ^ 2) * q11EdgeS000G023082P03LogH2)) = q11EdgeS000G023082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P03LogY ^ 2) 1 4 q11EdgeS000G023082P03LogH2 q11EdgeS000G023082P03LogH1 q11EdgeS000G023082P03LogH2_exact hBridge32
theorem q11EdgeS000G023082P03LogH0_exact : hsum (q11EdgeS000G023082P03LogY ^ 2) 0 6 = q11EdgeS000G023082P03LogH0 := by
  have hBridge1 : q11EdgeS000G023082P03LogY = N3.frac (-227562970157) (1971460285395) := rfl
  have hInt2 : (1971460285395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971460285395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3886655656889734850306025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227562970157 : Int) * (-227562970157 : Int) * (3886655656889734850306025 : Int) = (51784905386675672604649 : Int) * 1971460285395 * 1971460285395 := rfl
  have hBridge6 : (q11EdgeS000G023082P03LogY * q11EdgeS000G023082P03LogY) = N3.frac (51784905386675672604649) (3886655656889734850306025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P03LogY ^ 2) = (q11EdgeS000G023082P03LogY * q11EdgeS000G023082P03LogY) := pow_two q11EdgeS000G023082P03LogY
  have hBridge8 : (q11EdgeS000G023082P03LogY ^ 2) = N3.frac (51784905386675672604649) (3886655656889734850306025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P03LogH0 = N3.frac (7621993681505815430207093027830723658988515667525809539769719179194129272861070457686140028697739006962952000993765879287452) (7588021331360630372712987882459900785694708440007589822513031952364372555961969015618322504474533176680844587275547392578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P03LogH1 = N3.frac (656028043143363353937473244148754391566969092534023501467989787839216911918951236283963035618037623) (1952326627626406153880625845408949263495632722975760029027858789364441192806910664376898854739453125) := rfl
  have hInt19 : (3886655656889734850306025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1952326627626406153880625845408949263495632722975760029027858789364441192806910664376898854739453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7588021331360630372712987882459900785694708440007589822513031952364372555961969015618322504474533176680844587275547392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51784905386675672604649 : Int) * (656028043143363353937473244148754391566969092534023501467989787839216911918951236283963035618037623 : Int) * (7588021331360630372712987882459900785694708440007589822513031952364372555961969015618322504474533176680844587275547392578125 : Int) = (33972350145185057494105145370822873293807227518219717256687226829756716899101442067817524223205830282107413718218486709327 : Int) * 3886655656889734850306025 * 1952326627626406153880625845408949263495632722975760029027858789364441192806910664376898854739453125 := rfl
  have hBridge23 : ((q11EdgeS000G023082P03LogY ^ 2) * q11EdgeS000G023082P03LogH1) = N3.frac (33972350145185057494105145370822873293807227518219717256687226829756716899101442067817524223205830282107413718218486709327) (7588021331360630372712987882459900785694708440007589822513031952364372555961969015618322504474533176680844587275547392578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7588021331360630372712987882459900785694708440007589822513031952364372555961969015618322504474533176680844587275547392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7588021331360630372712987882459900785694708440007589822513031952364372555961969015618322504474533176680844587275547392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7588021331360630372712987882459900785694708440007589822513031952364372555961969015618322504474533176680844587275547392578125 + (33972350145185057494105145370822873293807227518219717256687226829756716899101442067817524223205830282107413718218486709327 : Int) * 1) * (7588021331360630372712987882459900785694708440007589822513031952364372555961969015618322504474533176680844587275547392578125 : Int) = (7621993681505815430207093027830723658988515667525809539769719179194129272861070457686140028697739006962952000993765879287452 : Int) * 1 * 7588021331360630372712987882459900785694708440007589822513031952364372555961969015618322504474533176680844587275547392578125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G023082P03LogY ^ 2) * q11EdgeS000G023082P03LogH1)) = N3.frac (7621993681505815430207093027830723658988515667525809539769719179194129272861070457686140028697739006962952000993765879287452) (7588021331360630372712987882459900785694708440007589822513031952364372555961969015618322504474533176680844587275547392578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7588021331360630372712987882459900785694708440007589822513031952364372555961969015618322504474533176680844587275547392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7588021331360630372712987882459900785694708440007589822513031952364372555961969015618322504474533176680844587275547392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7621993681505815430207093027830723658988515667525809539769719179194129272861070457686140028697739006962952000993765879287452 : Int) * 7588021331360630372712987882459900785694708440007589822513031952364372555961969015618322504474533176680844587275547392578125 = (7621993681505815430207093027830723658988515667525809539769719179194129272861070457686140028697739006962952000993765879287452 : Int) * 7588021331360630372712987882459900785694708440007589822513031952364372555961969015618322504474533176680844587275547392578125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G023082P03LogY ^ 2) * q11EdgeS000G023082P03LogH1)) = q11EdgeS000G023082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P03LogY ^ 2) 0 5 q11EdgeS000G023082P03LogH1 q11EdgeS000G023082P03LogH0 q11EdgeS000G023082P03LogH1_exact hBridge32
theorem q11EdgeS000G023082P03LogP0_exact : (q11EdgeS000G023082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G023082P03LogP0 := by
  have hBridge1 : q11EdgeS000G023082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G023082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G023082P03LogP1_exact : (q11EdgeS000G023082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G023082P03LogP1 := by
  have hBridge1 : q11EdgeS000G023082P03LogP1 = N3.frac (51784905386675672604649) (3886655656889734850306025) := rfl
  have hBridge2 : q11EdgeS000G023082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G023082P03LogY = N3.frac (-227562970157) (1971460285395) := rfl
  have hInt4 : (1971460285395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971460285395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3886655656889734850306025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227562970157 : Int) * (-227562970157 : Int) * (3886655656889734850306025 : Int) = (51784905386675672604649 : Int) * 1971460285395 * 1971460285395 := rfl
  have hBridge8 : (q11EdgeS000G023082P03LogY * q11EdgeS000G023082P03LogY) = N3.frac (51784905386675672604649) (3886655656889734850306025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P03LogY ^ 2) = (q11EdgeS000G023082P03LogY * q11EdgeS000G023082P03LogY) := pow_two q11EdgeS000G023082P03LogY
  have hBridge10 : (q11EdgeS000G023082P03LogY ^ 2) = N3.frac (51784905386675672604649) (3886655656889734850306025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3886655656889734850306025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3886655656889734850306025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (51784905386675672604649 : Int) * (3886655656889734850306025 : Int) = (51784905386675672604649 : Int) * 1 * 3886655656889734850306025 := rfl
  have hBridge15 : (q11EdgeS000G023082P03LogP0 * (q11EdgeS000G023082P03LogY ^ 2)) = N3.frac (51784905386675672604649) (3886655656889734850306025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3886655656889734850306025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3886655656889734850306025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51784905386675672604649 : Int) * 3886655656889734850306025 = (51784905386675672604649 : Int) * 3886655656889734850306025 := rfl
  have hBridge19 : (q11EdgeS000G023082P03LogP0 * (q11EdgeS000G023082P03LogY ^ 2)) = q11EdgeS000G023082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P03LogY ^ 2) 0 q11EdgeS000G023082P03LogP0 q11EdgeS000G023082P03LogP1 q11EdgeS000G023082P03LogP0_exact hBridge19
theorem q11EdgeS000G023082P03LogP2_exact : (q11EdgeS000G023082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G023082P03LogP2 := by
  have hBridge1 : q11EdgeS000G023082P03LogP2 = N3.frac (2681676425906951092803777830947701163856413201) (15106092195232976313356078898103884715036151300625) := rfl
  have hBridge2 : q11EdgeS000G023082P03LogP1 = N3.frac (51784905386675672604649) (3886655656889734850306025) := rfl
  have hBridge3 : q11EdgeS000G023082P03LogY = N3.frac (-227562970157) (1971460285395) := rfl
  have hInt4 : (1971460285395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971460285395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3886655656889734850306025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227562970157 : Int) * (-227562970157 : Int) * (3886655656889734850306025 : Int) = (51784905386675672604649 : Int) * 1971460285395 * 1971460285395 := rfl
  have hBridge8 : (q11EdgeS000G023082P03LogY * q11EdgeS000G023082P03LogY) = N3.frac (51784905386675672604649) (3886655656889734850306025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P03LogY ^ 2) = (q11EdgeS000G023082P03LogY * q11EdgeS000G023082P03LogY) := pow_two q11EdgeS000G023082P03LogY
  have hBridge10 : (q11EdgeS000G023082P03LogY ^ 2) = N3.frac (51784905386675672604649) (3886655656889734850306025) := hBridge9.trans hBridge8
  have hInt11 : (3886655656889734850306025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3886655656889734850306025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15106092195232976313356078898103884715036151300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51784905386675672604649 : Int) * (51784905386675672604649 : Int) * (15106092195232976313356078898103884715036151300625 : Int) = (2681676425906951092803777830947701163856413201 : Int) * 3886655656889734850306025 * 3886655656889734850306025 := rfl
  have hBridge15 : (q11EdgeS000G023082P03LogP1 * (q11EdgeS000G023082P03LogY ^ 2)) = N3.frac (2681676425906951092803777830947701163856413201) (15106092195232976313356078898103884715036151300625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15106092195232976313356078898103884715036151300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15106092195232976313356078898103884715036151300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2681676425906951092803777830947701163856413201 : Int) * 15106092195232976313356078898103884715036151300625 = (2681676425906951092803777830947701163856413201 : Int) * 15106092195232976313356078898103884715036151300625 := rfl
  have hBridge19 : (q11EdgeS000G023082P03LogP1 * (q11EdgeS000G023082P03LogY ^ 2)) = q11EdgeS000G023082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P03LogY ^ 2) 1 q11EdgeS000G023082P03LogP1 q11EdgeS000G023082P03LogP2 q11EdgeS000G023082P03LogP1_exact hBridge19
theorem q11EdgeS000G023082P03LogP3_exact : (q11EdgeS000G023082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G023082P03LogP3 := by
  have hBridge1 : q11EdgeS000G023082P03LogP3 = N3.frac (138870359993270036876091311145979992971809997348588152030962457571449) (58712178684100120304054057150561306634554624893188136726957827483023765625) := rfl
  have hBridge2 : q11EdgeS000G023082P03LogP2 = N3.frac (2681676425906951092803777830947701163856413201) (15106092195232976313356078898103884715036151300625) := rfl
  have hBridge3 : q11EdgeS000G023082P03LogY = N3.frac (-227562970157) (1971460285395) := rfl
  have hInt4 : (1971460285395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971460285395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3886655656889734850306025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227562970157 : Int) * (-227562970157 : Int) * (3886655656889734850306025 : Int) = (51784905386675672604649 : Int) * 1971460285395 * 1971460285395 := rfl
  have hBridge8 : (q11EdgeS000G023082P03LogY * q11EdgeS000G023082P03LogY) = N3.frac (51784905386675672604649) (3886655656889734850306025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P03LogY ^ 2) = (q11EdgeS000G023082P03LogY * q11EdgeS000G023082P03LogY) := pow_two q11EdgeS000G023082P03LogY
  have hBridge10 : (q11EdgeS000G023082P03LogY ^ 2) = N3.frac (51784905386675672604649) (3886655656889734850306025) := hBridge9.trans hBridge8
  have hInt11 : (15106092195232976313356078898103884715036151300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3886655656889734850306025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58712178684100120304054057150561306634554624893188136726957827483023765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2681676425906951092803777830947701163856413201 : Int) * (51784905386675672604649 : Int) * (58712178684100120304054057150561306634554624893188136726957827483023765625 : Int) = (138870359993270036876091311145979992971809997348588152030962457571449 : Int) * 15106092195232976313356078898103884715036151300625 * 3886655656889734850306025 := rfl
  have hBridge15 : (q11EdgeS000G023082P03LogP2 * (q11EdgeS000G023082P03LogY ^ 2)) = N3.frac (138870359993270036876091311145979992971809997348588152030962457571449) (58712178684100120304054057150561306634554624893188136726957827483023765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58712178684100120304054057150561306634554624893188136726957827483023765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58712178684100120304054057150561306634554624893188136726957827483023765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (138870359993270036876091311145979992971809997348588152030962457571449 : Int) * 58712178684100120304054057150561306634554624893188136726957827483023765625 = (138870359993270036876091311145979992971809997348588152030962457571449 : Int) * 58712178684100120304054057150561306634554624893188136726957827483023765625 := rfl
  have hBridge19 : (q11EdgeS000G023082P03LogP2 * (q11EdgeS000G023082P03LogY ^ 2)) = q11EdgeS000G023082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P03LogY ^ 2) 2 q11EdgeS000G023082P03LogP2 q11EdgeS000G023082P03LogP3 q11EdgeS000G023082P03LogP2_exact hBridge19
theorem q11EdgeS000G023082P03LogP4_exact : (q11EdgeS000G023082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G023082P03LogP4 := by
  have hBridge1 : q11EdgeS000G023082P03LogP4 = N3.frac (7191388453265079354222316605118138065770487464782453888544432948541067802925949096847066401) (228194021410878641362670553359487576252736292295868055340918559795843775782625921810286879125390625) := rfl
  have hBridge2 : q11EdgeS000G023082P03LogP3 = N3.frac (138870359993270036876091311145979992971809997348588152030962457571449) (58712178684100120304054057150561306634554624893188136726957827483023765625) := rfl
  have hBridge3 : q11EdgeS000G023082P03LogY = N3.frac (-227562970157) (1971460285395) := rfl
  have hInt4 : (1971460285395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971460285395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3886655656889734850306025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227562970157 : Int) * (-227562970157 : Int) * (3886655656889734850306025 : Int) = (51784905386675672604649 : Int) * 1971460285395 * 1971460285395 := rfl
  have hBridge8 : (q11EdgeS000G023082P03LogY * q11EdgeS000G023082P03LogY) = N3.frac (51784905386675672604649) (3886655656889734850306025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P03LogY ^ 2) = (q11EdgeS000G023082P03LogY * q11EdgeS000G023082P03LogY) := pow_two q11EdgeS000G023082P03LogY
  have hBridge10 : (q11EdgeS000G023082P03LogY ^ 2) = N3.frac (51784905386675672604649) (3886655656889734850306025) := hBridge9.trans hBridge8
  have hInt11 : (58712178684100120304054057150561306634554624893188136726957827483023765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3886655656889734850306025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (228194021410878641362670553359487576252736292295868055340918559795843775782625921810286879125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (138870359993270036876091311145979992971809997348588152030962457571449 : Int) * (51784905386675672604649 : Int) * (228194021410878641362670553359487576252736292295868055340918559795843775782625921810286879125390625 : Int) = (7191388453265079354222316605118138065770487464782453888544432948541067802925949096847066401 : Int) * 58712178684100120304054057150561306634554624893188136726957827483023765625 * 3886655656889734850306025 := rfl
  have hBridge15 : (q11EdgeS000G023082P03LogP3 * (q11EdgeS000G023082P03LogY ^ 2)) = N3.frac (7191388453265079354222316605118138065770487464782453888544432948541067802925949096847066401) (228194021410878641362670553359487576252736292295868055340918559795843775782625921810286879125390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (228194021410878641362670553359487576252736292295868055340918559795843775782625921810286879125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (228194021410878641362670553359487576252736292295868055340918559795843775782625921810286879125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7191388453265079354222316605118138065770487464782453888544432948541067802925949096847066401 : Int) * 228194021410878641362670553359487576252736292295868055340918559795843775782625921810286879125390625 = (7191388453265079354222316605118138065770487464782453888544432948541067802925949096847066401 : Int) * 228194021410878641362670553359487576252736292295868055340918559795843775782625921810286879125390625 := rfl
  have hBridge19 : (q11EdgeS000G023082P03LogP3 * (q11EdgeS000G023082P03LogY ^ 2)) = q11EdgeS000G023082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P03LogY ^ 2) 3 q11EdgeS000G023082P03LogP3 q11EdgeS000G023082P03LogP4 q11EdgeS000G023082P03LogP3_exact hBridge19
theorem q11EdgeS000G023082P03LogP5_exact : (q11EdgeS000G023082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G023082P03LogP5 := by
  have hBridge1 : q11EdgeS000G023082P03LogP5 = N3.frac (372405370651164041303445004581482570644792634106110721827545214774246758263640646211424172336981582294778324298249) (886911584185008744862557025222585806120160726754133875358666072354277311735814560267076656367153228443215601110128916015625) := rfl
  have hBridge2 : q11EdgeS000G023082P03LogP4 = N3.frac (7191388453265079354222316605118138065770487464782453888544432948541067802925949096847066401) (228194021410878641362670553359487576252736292295868055340918559795843775782625921810286879125390625) := rfl
  have hBridge3 : q11EdgeS000G023082P03LogY = N3.frac (-227562970157) (1971460285395) := rfl
  have hInt4 : (1971460285395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971460285395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3886655656889734850306025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227562970157 : Int) * (-227562970157 : Int) * (3886655656889734850306025 : Int) = (51784905386675672604649 : Int) * 1971460285395 * 1971460285395 := rfl
  have hBridge8 : (q11EdgeS000G023082P03LogY * q11EdgeS000G023082P03LogY) = N3.frac (51784905386675672604649) (3886655656889734850306025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P03LogY ^ 2) = (q11EdgeS000G023082P03LogY * q11EdgeS000G023082P03LogY) := pow_two q11EdgeS000G023082P03LogY
  have hBridge10 : (q11EdgeS000G023082P03LogY ^ 2) = N3.frac (51784905386675672604649) (3886655656889734850306025) := hBridge9.trans hBridge8
  have hInt11 : (228194021410878641362670553359487576252736292295868055340918559795843775782625921810286879125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3886655656889734850306025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (886911584185008744862557025222585806120160726754133875358666072354277311735814560267076656367153228443215601110128916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7191388453265079354222316605118138065770487464782453888544432948541067802925949096847066401 : Int) * (51784905386675672604649 : Int) * (886911584185008744862557025222585806120160726754133875358666072354277311735814560267076656367153228443215601110128916015625 : Int) = (372405370651164041303445004581482570644792634106110721827545214774246758263640646211424172336981582294778324298249 : Int) * 228194021410878641362670553359487576252736292295868055340918559795843775782625921810286879125390625 * 3886655656889734850306025 := rfl
  have hBridge15 : (q11EdgeS000G023082P03LogP4 * (q11EdgeS000G023082P03LogY ^ 2)) = N3.frac (372405370651164041303445004581482570644792634106110721827545214774246758263640646211424172336981582294778324298249) (886911584185008744862557025222585806120160726754133875358666072354277311735814560267076656367153228443215601110128916015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (886911584185008744862557025222585806120160726754133875358666072354277311735814560267076656367153228443215601110128916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (886911584185008744862557025222585806120160726754133875358666072354277311735814560267076656367153228443215601110128916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (372405370651164041303445004581482570644792634106110721827545214774246758263640646211424172336981582294778324298249 : Int) * 886911584185008744862557025222585806120160726754133875358666072354277311735814560267076656367153228443215601110128916015625 = (372405370651164041303445004581482570644792634106110721827545214774246758263640646211424172336981582294778324298249 : Int) * 886911584185008744862557025222585806120160726754133875358666072354277311735814560267076656367153228443215601110128916015625 := rfl
  have hBridge19 : (q11EdgeS000G023082P03LogP4 * (q11EdgeS000G023082P03LogY ^ 2)) = q11EdgeS000G023082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P03LogY ^ 2) 4 q11EdgeS000G023082P03LogP4 q11EdgeS000G023082P03LogP5 q11EdgeS000G023082P03LogP4_exact hBridge19
theorem q11EdgeS000G023082P03LogP6_exact : (q11EdgeS000G023082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G023082P03LogP6 := by
  have hBridge1 : q11EdgeS000G023082P03LogP6 = N3.frac (19284976884660415196437443947077679151670945637436223600754559418985820698760175931645538856842968232422355684684303523359779506939959601) (3447119925833700534219046450113090528901669716732217055556360995608152422743336694037072278785960567544546747282820663426993329526551908554931640625) := rfl
  have hBridge2 : q11EdgeS000G023082P03LogP5 = N3.frac (372405370651164041303445004581482570644792634106110721827545214774246758263640646211424172336981582294778324298249) (886911584185008744862557025222585806120160726754133875358666072354277311735814560267076656367153228443215601110128916015625) := rfl
  have hBridge3 : q11EdgeS000G023082P03LogY = N3.frac (-227562970157) (1971460285395) := rfl
  have hInt4 : (1971460285395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971460285395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3886655656889734850306025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227562970157 : Int) * (-227562970157 : Int) * (3886655656889734850306025 : Int) = (51784905386675672604649 : Int) * 1971460285395 * 1971460285395 := rfl
  have hBridge8 : (q11EdgeS000G023082P03LogY * q11EdgeS000G023082P03LogY) = N3.frac (51784905386675672604649) (3886655656889734850306025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P03LogY ^ 2) = (q11EdgeS000G023082P03LogY * q11EdgeS000G023082P03LogY) := pow_two q11EdgeS000G023082P03LogY
  have hBridge10 : (q11EdgeS000G023082P03LogY ^ 2) = N3.frac (51784905386675672604649) (3886655656889734850306025) := hBridge9.trans hBridge8
  have hInt11 : (886911584185008744862557025222585806120160726754133875358666072354277311735814560267076656367153228443215601110128916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3886655656889734850306025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3447119925833700534219046450113090528901669716732217055556360995608152422743336694037072278785960567544546747282820663426993329526551908554931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (372405370651164041303445004581482570644792634106110721827545214774246758263640646211424172336981582294778324298249 : Int) * (51784905386675672604649 : Int) * (3447119925833700534219046450113090528901669716732217055556360995608152422743336694037072278785960567544546747282820663426993329526551908554931640625 : Int) = (19284976884660415196437443947077679151670945637436223600754559418985820698760175931645538856842968232422355684684303523359779506939959601 : Int) * 886911584185008744862557025222585806120160726754133875358666072354277311735814560267076656367153228443215601110128916015625 * 3886655656889734850306025 := rfl
  have hBridge15 : (q11EdgeS000G023082P03LogP5 * (q11EdgeS000G023082P03LogY ^ 2)) = N3.frac (19284976884660415196437443947077679151670945637436223600754559418985820698760175931645538856842968232422355684684303523359779506939959601) (3447119925833700534219046450113090528901669716732217055556360995608152422743336694037072278785960567544546747282820663426993329526551908554931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3447119925833700534219046450113090528901669716732217055556360995608152422743336694037072278785960567544546747282820663426993329526551908554931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3447119925833700534219046450113090528901669716732217055556360995608152422743336694037072278785960567544546747282820663426993329526551908554931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19284976884660415196437443947077679151670945637436223600754559418985820698760175931645538856842968232422355684684303523359779506939959601 : Int) * 3447119925833700534219046450113090528901669716732217055556360995608152422743336694037072278785960567544546747282820663426993329526551908554931640625 = (19284976884660415196437443947077679151670945637436223600754559418985820698760175931645538856842968232422355684684303523359779506939959601 : Int) * 3447119925833700534219046450113090528901669716732217055556360995608152422743336694037072278785960567544546747282820663426993329526551908554931640625 := rfl
  have hBridge19 : (q11EdgeS000G023082P03LogP5 * (q11EdgeS000G023082P03LogY ^ 2)) = q11EdgeS000G023082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P03LogY ^ 2) 5 q11EdgeS000G023082P03LogP5 q11EdgeS000G023082P03LogP6 q11EdgeS000G023082P03LogP5_exact hBridge19
def q11EdgeS000G023082P03LogPositive : QI := ⟨((158660011531 : Rat) / 137438953472), ((1269280092253 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G023082P03LogPositive_exact : logPos q11EdgeS000G023082P03LogArgument q11EdgeS000G023082P03LogK = q11EdgeS000G023082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G023082P03LogArgument q11EdgeS000G023082P03LogK q11EdgeS000G023082P03LogDown q11EdgeS000G023082P03LogUp q11EdgeS000G023082P03LogY q11EdgeS000G023082P03LogH0 q11EdgeS000G023082P03LogP6 q11EdgeS000G023082P03LogPositive
    q11EdgeS000G023082P03LogDown_exact q11EdgeS000G023082P03LogUp_exact q11EdgeS000G023082P03LogY_exact q11EdgeS000G023082P03LogH0_exact q11EdgeS000G023082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P03LogDown = N3.frac (871948657619) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G023082P03LogUp = N3.frac (217987164405) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G023082P03LogY = N3.frac (-227562970157) (1971460285395) := rfl
  have hBridge7 : q11EdgeS000G023082P03LogH0 = N3.frac (7621993681505815430207093027830723658988515667525809539769719179194129272861070457686140028697739006962952000993765879287452) (7588021331360630372712987882459900785694708440007589822513031952364372555961969015618322504474533176680844587275547392578125) := rfl
  have hBridge8 : q11EdgeS000G023082P03LogP6 = N3.frac (19284976884660415196437443947077679151670945637436223600754559418985820698760175931645538856842968232422355684684303523359779506939959601) (3447119925833700534219046450113090528901669716732217055556360995608152422743336694037072278785960567544546747282820663426993329526551908554931640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (871948657619 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 871948657618 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G023082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1971460285395 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1971460285394 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-227562970157 : Int) * 1 < (0 : Int) * 1971460285395 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227562970156 rfl
  have hBridge16 : q11EdgeS000G023082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G023082P03LogY) = N3.frac (227562970157) (1971460285395) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-227562970157) (1971460285395))
  have hInt18 : (1971460285395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7588021331360630372712987882459900785694708440007589822513031952364372555961969015618322504474533176680844587275547392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14959482699507576218255852311177572717609074634478678267457639368915019964206889044297045297062514341008613828859891648076918417333984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-227562970157 : Int) * (7621993681505815430207093027830723658988515667525809539769719179194129272861070457686140028697739006962952000993765879287452 : Int) * (14959482699507576218255852311177572717609074634478678267457639368915019964206889044297045297062514341008613828859891648076918417333984375 : Int) = (-1734483520681350439566166827021965738458117435654902730325882510227224175029683886569505414623066705214885061406767779131335303900569964 : Int) * 1971460285395 * 7588021331360630372712987882459900785694708440007589822513031952364372555961969015618322504474533176680844587275547392578125 := rfl
  have hBridge22 : (q11EdgeS000G023082P03LogY * q11EdgeS000G023082P03LogH0) = N3.frac (-1734483520681350439566166827021965738458117435654902730325882510227224175029683886569505414623066705214885061406767779131335303900569964) (14959482699507576218255852311177572717609074634478678267457639368915019964206889044297045297062514341008613828859891648076918417333984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14959482699507576218255852311177572717609074634478678267457639368915019964206889044297045297062514341008613828859891648076918417333984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14959482699507576218255852311177572717609074634478678267457639368915019964206889044297045297062514341008613828859891648076918417333984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1734483520681350439566166827021965738458117435654902730325882510227224175029683886569505414623066705214885061406767779131335303900569964 : Int) * (14959482699507576218255852311177572717609074634478678267457639368915019964206889044297045297062514341008613828859891648076918417333984375 : Int) = (-3468967041362700879132333654043931476916234871309805460651765020454448350059367773139010829246133410429770122813535558262670607801139928 : Int) * 1 * 14959482699507576218255852311177572717609074634478678267457639368915019964206889044297045297062514341008613828859891648076918417333984375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G023082P03LogY * q11EdgeS000G023082P03LogH0)) = N3.frac (-3468967041362700879132333654043931476916234871309805460651765020454448350059367773139010829246133410429770122813535558262670607801139928) (14959482699507576218255852311177572717609074634478678267457639368915019964206889044297045297062514341008613828859891648076918417333984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1971460285395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3447119925833700534219046450113090528901669716732217055556360995608152422743336694037072278785960567544546747282820663426993329526551908554931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6795860032774898488500445277984715084133957275640925443138230018909294516930239247660902309445612824610588304774108565900383508175177305869987474261278076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (227562970157 : Int) * (19284976884660415196437443947077679151670945637436223600754559418985820698760175931645538856842968232422355684684303523359779506939959601 : Int) * (6795860032774898488500445277984715084133957275640925443138230018909294516930239247660902309445612824610588304774108565900383508175177305869987474261278076171875 : Int) = (4388546619282412894426123349646198188152516478775868693249288887744353574878114802433123430781940275110027566493453464652651456311878201073148627357 : Int) * 1971460285395 * 3447119925833700534219046450113090528901669716732217055556360995608152422743336694037072278785960567544546747282820663426993329526551908554931640625 := rfl
  have hBridge32 : ((-q11EdgeS000G023082P03LogY) * q11EdgeS000G023082P03LogP6) = N3.frac (4388546619282412894426123349646198188152516478775868693249288887744353574878114802433123430781940275110027566493453464652651456311878201073148627357) (6795860032774898488500445277984715084133957275640925443138230018909294516930239247660902309445612824610588304774108565900383508175177305869987474261278076171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1971460285395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1971460285395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3886655656889734850306025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-227562970157 : Int) * (-227562970157 : Int) * (3886655656889734850306025 : Int) = (51784905386675672604649 : Int) * 1971460285395 * 1971460285395 := rfl
  have hBridge37 : (q11EdgeS000G023082P03LogY * q11EdgeS000G023082P03LogY) = N3.frac (51784905386675672604649) (3886655656889734850306025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G023082P03LogY ^ 2) = (q11EdgeS000G023082P03LogY * q11EdgeS000G023082P03LogY) := pow_two q11EdgeS000G023082P03LogY
  have hBridge39 : (q11EdgeS000G023082P03LogY ^ 2) = N3.frac (51784905386675672604649) (3886655656889734850306025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3886655656889734850306025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3886655656889734850306025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3886655656889734850306025 - (51784905386675672604649 : Int) * 1) * (3886655656889734850306025 : Int) = (3834870751503059177701376 : Int) * 1 * 3886655656889734850306025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G023082P03LogY ^ 2)) = N3.frac (3834870751503059177701376) (3886655656889734850306025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6795860032774898488500445277984715084133957275640925443138230018909294516930239247660902309445612824610588304774108565900383508175177305869987474261278076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3886655656889734850306025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6705313557891151699629911921865312997248846693980359693646204227573884006676787256407732392386674216009241791169342098104171945379434089458994826444800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3834870751503059177701376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4388546619282412894426123349646198188152516478775868693249288887744353574878114802433123430781940275110027566493453464652651456311878201073148627357 : Int) * 3886655656889734850306025 * (6705313557891151699629911921865312997248846693980359693646204227573884006676787256407732392386674216009241791169342098104171945379434089458994826444800000000000 : Int) = (4388546619282412894426123349646198188152516478775868693249288887744353574878114802433123430781940275110027566493453464652651456311878201073148627357 : Int) * 6795860032774898488500445277984715084133957275640925443138230018909294516930239247660902309445612824610588304774108565900383508175177305869987474261278076171875 * (3834870751503059177701376 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G023082P03LogY) * q11EdgeS000G023082P03LogP6) / ((1 : Rat) - (q11EdgeS000G023082P03LogY ^ 2))) = N3.frac (4388546619282412894426123349646198188152516478775868693249288887744353574878114802433123430781940275110027566493453464652651456311878201073148627357) (6705313557891151699629911921865312997248846693980359693646204227573884006676787256407732392386674216009241791169342098104171945379434089458994826444800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6705313557891151699629911921865312997248846693980359693646204227573884006676787256407732392386674216009241791169342098104171945379434089458994826444800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3352656778945575849814955960932656498624423346990179846823102113786942003338393628203866196193337108004620895584671049052085972689717044729497413222400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4388546619282412894426123349646198188152516478775868693249288887744353574878114802433123430781940275110027566493453464652651456311878201073148627357 : Int) * (3352656778945575849814955960932656498624423346990179846823102113786942003338393628203866196193337108004620895584671049052085972689717044729497413222400000000000 : Int) = (4388546619282412894426123349646198188152516478775868693249288887744353574878114802433123430781940275110027566493453464652651456311878201073148627357 : Int) * 1 * 6705313557891151699629911921865312997248846693980359693646204227573884006676787256407732392386674216009241791169342098104171945379434089458994826444800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G023082P03LogY) * q11EdgeS000G023082P03LogP6) / ((1 : Rat) - (q11EdgeS000G023082P03LogY ^ 2)))) = N3.frac (4388546619282412894426123349646198188152516478775868693249288887744353574878114802433123430781940275110027566493453464652651456311878201073148627357) (3352656778945575849814955960932656498624423346990179846823102113786942003338393628203866196193337108004620895584671049052085972689717044729497413222400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G023082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G023082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G023082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G023082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((217987164405 : Int) * 1099511627776 - (871948657619 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G023082P03LogUp - q11EdgeS000G023082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (871948657619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (871948657619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (871948657619 : Int) = (1 : Int) * 1099511627776 * (871948657619 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G023082P03LogUp - q11EdgeS000G023082P03LogDown) / q11EdgeS000G023082P03LogDown) = N3.frac (1) (871948657619) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (14959482699507576218255852311177572717609074634478678267457639368915019964206889044297045297062514341008613828859891648076918417333984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3352656778945575849814955960932656498624423346990179846823102113786942003338393628203866196193337108004620895584671049052085972689717044729497413222400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (51630914395761868087150321798362910078816119543648769641075772552318906851411261874339539421377391463271161792003934155402123979421642488834260163624960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3468967041362700879132333654043931476916234871309805460651765020454448350059367773139010829246133410429770122813535558262670607801139928 : Int) * 3352656778945575849814955960932656498624423346990179846823102113786942003338393628203866196193337108004620895584671049052085972689717044729497413222400000000000 - (4388546619282412894426123349646198188152516478775868693249288887744353574878114802433123430781940275110027566493453464652651456311878201073148627357 : Int) * 14959482699507576218255852311177572717609074634478678267457639368915019964206889044297045297062514341008613828859891648076918417333984375) * (51630914395761868087150321798362910078816119543648769641075772552318906851411261874339539421377391463271161792003934155402123979421642488834260163624960000000000 : Int) = (-11972736220432515659879850429334249960976978444231081458539401460543983702407419539500158802651082619831960122435574726915794798311725220683217342349312905588133 : Int) * 14959482699507576218255852311177572717609074634478678267457639368915019964206889044297045297062514341008613828859891648076918417333984375 * 3352656778945575849814955960932656498624423346990179846823102113786942003338393628203866196193337108004620895584671049052085972689717044729497413222400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G023082P03LogY * q11EdgeS000G023082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G023082P03LogY) * q11EdgeS000G023082P03LogP6) / ((1 : Rat) - (q11EdgeS000G023082P03LogY ^ 2))))) = N3.frac (-11972736220432515659879850429334249960976978444231081458539401460543983702407419539500158802651082619831960122435574726915794798311725220683217342349312905588133) (51630914395761868087150321798362910078816119543648769641075772552318906851411261874339539421377391463271161792003934155402123979421642488834260163624960000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G023082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (51630914395761868087150321798362910078816119543648769641075772552318906851411261874339539421377391463271161792003934155402123979421642488834260163624960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2521040741980559965192886806560688968692193337092225080130652956656196623604065521207985323309442942542537196875192097431744334932697387150110359552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-11972736220432515659879850429334249960976978444231081458539401460543983702407419539500158802651082619831960122435574726915794798311725220683217342349312905588133 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 51630914395761868087150321798362910078816119543648769641075772552318906851411261874339539421377391463271161792003934155402123979421642488834260163624960000000000) * (2521040741980559965192886806560688968692193337092225080130652956656196623604065521207985323309442942542537196875192097431744334932697387150110359552000000000000000000000 : Int) = (2910298303997848957325960292526365197110539193969407302033911556106717811336446439107672557074853327385442570064764768150534932648297244675613983666501652711912966361743 : Int) * 51630914395761868087150321798362910078816119543648769641075772552318906851411261874339539421377391463271161792003934155402123979421642488834260163624960000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G023082P03LogY * q11EdgeS000G023082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G023082P03LogY) * q11EdgeS000G023082P03LogP6) / ((1 : Rat) - (q11EdgeS000G023082P03LogY ^ 2))))) + ((q11EdgeS000G023082P03LogK : Rat) * L2.lo)) = N3.frac (2910298303997848957325960292526365197110539193969407302033911556106717811336446439107672557074853327385442570064764768150534932648297244675613983666501652711912966361743) (2521040741980559965192886806560688968692193337092225080130652956656196623604065521207985323309442942542537196875192097431744334932697387150110359552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (14959482699507576218255852311177572717609074634478678267457639368915019964206889044297045297062514341008613828859891648076918417333984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3352656778945575849814955960932656498624423346990179846823102113786942003338393628203866196193337108004620895584671049052085972689717044729497413222400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (258154571978809340435751608991814550394080597718243848205378862761594534257056309371697697106886957316355808960019670777010619897108212444171300818124800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3468967041362700879132333654043931476916234871309805460651765020454448350059367773139010829246133410429770122813535558262670607801139928 : Int) * 3352656778945575849814955960932656498624423346990179846823102113786942003338393628203866196193337108004620895584671049052085972689717044729497413222400000000000 + (4388546619282412894426123349646198188152516478775868693249288887744353574878114802433123430781940275110027566493453464652651456311878201073148627357 : Int) * 14959482699507576218255852311177572717609074634478678267457639368915019964206889044297045297062514341008613828859891648076918417333984375) * (258154571978809340435751608991814550394080597718243848205378862761594534257056309371697697106886957316355808960019670777010619897108212444171300818124800000000000 : Int) = (-59863681101486742120029760560929626809039377700179919754965523523959528023324467246969564333680712090819381809810929389338982158002117779144057468781299639327687 : Int) * 14959482699507576218255852311177572717609074634478678267457639368915019964206889044297045297062514341008613828859891648076918417333984375 * 3352656778945575849814955960932656498624423346990179846823102113786942003338393628203866196193337108004620895584671049052085972689717044729497413222400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G023082P03LogY * q11EdgeS000G023082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082P03LogY) * q11EdgeS000G023082P03LogP6) / ((1 : Rat) - (q11EdgeS000G023082P03LogY ^ 2))))) = N3.frac (-59863681101486742120029760560929626809039377700179919754965523523959528023324467246969564333680712090819381809810929389338982158002117779144057468781299639327687) (258154571978809340435751608991814550394080597718243848205378862761594534257056309371697697106886957316355808960019670777010619897108212444171300818124800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (258154571978809340435751608991814550394080597718243848205378862761594534257056309371697697106886957316355808960019670777010619897108212444171300818124800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (871948657619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (258154571978809340435751608991814550394080597718243848205378862761594534257056309371697697106886957316355808960019670777010619897108212444171300818124800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-59863681101486742120029760560929626809039377700179919754965523523959528023324467246969564333680712090819381809810929389338982158002117779144057468781299639327687 : Int) * 871948657619 + (1 : Int) * 258154571978809340435751608991814550394080597718243848205378862761594534257056309371697697106886957316355808960019670777010619897108212444171300818124800000000000) * (258154571978809340435751608991814550394080597718243848205378862761594534257056309371697697106886957316355808960019670777010619897108212444171300818124800000000000 : Int) = (-59863681101190675866904555816504806997437957816333706445622198496369215821394908817404072564742006916423054418753282340408053937662229060780314297402099639327687 : Int) * 258154571978809340435751608991814550394080597718243848205378862761594534257056309371697697106886957316355808960019670777010619897108212444171300818124800000000000 * 871948657619 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G023082P03LogY * q11EdgeS000G023082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082P03LogY) * q11EdgeS000G023082P03LogP6) / ((1 : Rat) - (q11EdgeS000G023082P03LogY ^ 2))))) + ((q11EdgeS000G023082P03LogUp - q11EdgeS000G023082P03LogDown) / q11EdgeS000G023082P03LogDown)) = N3.frac (-59863681101190675866904555816504806997437957816333706445622198496369215821394908817404072564742006916423054418753282340408053937662229060780314297402099639327687) (258154571978809340435751608991814550394080597718243848205378862761594534257056309371697697106886957316355808960019670777010619897108212444171300818124800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G023082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (258154571978809340435751608991814550394080597718243848205378862761594534257056309371697697106886957316355808960019670777010619897108212444171300818124800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2521040741980559965192886806560688968692193337092225080130652956656196623604065521207985323309442942542537196875192097431744334932697387150110359552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-59863681101190675866904555816504806997437957816333706445622198496369215821394908817404072564742006916423054418753282340408053937662229060780314297402099639327687 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 258154571978809340435751608991814550394080597718243848205378862761594534257056309371697697106886957316355808960019670777010619897108212444171300818124800000000000) * (2521040741980559965192886806560688968692193337092225080130652956656196623604065521207985323309442942542537196875192097431744334932697387150110359552000000000000000000000 : Int) = (2910298304007340192023333392859607985082398936379615602306010872530420842460010370803179495717700190681147077756545678392757898193379631239967437320199712414074300362097 : Int) * 258154571978809340435751608991814550394080597718243848205378862761594534257056309371697697106886957316355808960019670777010619897108212444171300818124800000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G023082P03LogY * q11EdgeS000G023082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082P03LogY) * q11EdgeS000G023082P03LogP6) / ((1 : Rat) - (q11EdgeS000G023082P03LogY ^ 2))))) + ((q11EdgeS000G023082P03LogUp - q11EdgeS000G023082P03LogDown) / q11EdgeS000G023082P03LogDown)) + ((q11EdgeS000G023082P03LogK : Rat) * L2.hi)) = N3.frac (2910298304007340192023333392859607985082398936379615602306010872530420842460010370803179495717700190681147077756545678392757898193379631239967437320199712414074300362097) (2521040741980559965192886806560688968692193337092225080130652956656196623604065521207985323309442942542537196875192097431744334932697387150110359552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2521040741980559965192886806560688968692193337092225080130652956656196623604065521207985323309442942542537196875192097431744334932697387150110359552000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1269280092248 : Int) * 2521040741980559965192886806560688968692193337092225080130652956656196623604065521207985323309442942542537196875192097431744334932697387150110359552000000000000000000000 ≤ (2910298303997848957325960292526365197110539193969407302033911556106717811336446439107672557074853327385442570064764768150534932648297244675613983666501652711912966361743 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 355476629327926513231499479580898144479615613432193890263257882233871272008106595736404310133621464359277200844851474354281574619433277840100943773670431240778382573568 rfl
  have hInt115 : (2910298303997848957325960292526365197110539193969407302033911556106717811336446439107672557074853327385442570064764768150534932648297244675613983666501652711912966361743 : Int) * 1099511627776 < ((1269280092248 : Int)+1) * 2521040741980559965192886806560688968692193337092225080130652956656196623604065521207985323309442942542537196875192097431744334932697387150110359552000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2165564112652633451961387326979790824212577723660031189867395074422325351595958925471581013175821478183259996030340623077462760313264109310009415778329568759221617426431 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G023082P03LogY * q11EdgeS000G023082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G023082P03LogY) * q11EdgeS000G023082P03LogP6) / ((1 : Rat) - (q11EdgeS000G023082P03LogY ^ 2))))) + ((q11EdgeS000G023082P03LogK : Rat) * L2.lo))) = N3.frac (1269280092248) 1099511627776 := root129_rdn_cert (1269280092248 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2521040741980559965192886806560688968692193337092225080130652956656196623604065521207985323309442942542537196875192097431744334932697387150110359552000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1269280092253 : Int)-1) * 2521040741980559965192886806560688968692193337092225080130652956656196623604065521207985323309442942542537196875192097431744334932697387150110359552000000000000000000000 < (2910298304007340192023333392859607985082398936379615602306010872530420842460010370803179495717700190681147077756545678392757898193379631239967437320199712414074300362097 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 707036573118434951059498100890081329123032016465396687503256715904053506521158203603573977851660975079869530133606375830802198287781733024587730701908523337618682806271 rfl
  have hInt119 : (2910298304007340192023333392859607985082398936379615602306010872530420842460010370803179495717700190681147077756545678392757898193379631239967437320199712414074300362097 : Int) * 1099511627776 ≤ (1269280092253 : Int) * 2521040741980559965192886806560688968692193337092225080130652956656196623604065521207985323309442942542537196875192097431744334932697387150110359552000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1814004168862125014133388705670607639569161320626828392627396240752143117082907317604411345457781967462667666741585721600942136644915654125522628850091476662381317193728 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G023082P03LogY * q11EdgeS000G023082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082P03LogY) * q11EdgeS000G023082P03LogP6) / ((1 : Rat) - (q11EdgeS000G023082P03LogY ^ 2))))) + ((q11EdgeS000G023082P03LogUp - q11EdgeS000G023082P03LogDown) / q11EdgeS000G023082P03LogDown)) + ((q11EdgeS000G023082P03LogK : Rat) * L2.hi))) = N3.frac (1269280092253) 1099511627776 := root129_rup_cert (1269280092253 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G023082P03LogPositive.lo = N3.frac (158660011531) (137438953472) := rfl
  have hBridge122 : q11EdgeS000G023082P03LogPositive.hi = N3.frac (1269280092253) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1269280092248 : Int) * 137438953472 = (158660011531 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G023082P03LogY * q11EdgeS000G023082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G023082P03LogY) * q11EdgeS000G023082P03LogP6) / ((1 : Rat) - (q11EdgeS000G023082P03LogY ^ 2))))) + ((q11EdgeS000G023082P03LogK : Rat) * L2.lo))) = q11EdgeS000G023082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1269280092253 : Int) * 1099511627776 = (1269280092253 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G023082P03LogY * q11EdgeS000G023082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082P03LogY) * q11EdgeS000G023082P03LogP6) / ((1 : Rat) - (q11EdgeS000G023082P03LogY ^ 2))))) + ((q11EdgeS000G023082P03LogUp - q11EdgeS000G023082P03LogDown) / q11EdgeS000G023082P03LogDown)) + ((q11EdgeS000G023082P03LogK : Rat) * L2.hi))) = q11EdgeS000G023082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G023082P03LogValue : QI := ⟨((158660011531 : Rat) / 137438953472), ((1269280092253 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G023082P03LogValue_exact : logI q11EdgeS000G023082P03LogArgument = q11EdgeS000G023082P03LogValue := by
  refine q11LogI082_exact q11EdgeS000G023082P03LogArgument q11EdgeS000G023082P03LogK q11EdgeS000G023082P03LogPositive q11EdgeS000G023082P03LogValue q11EdgeS000G023082P03LogK_exact q11EdgeS000G023082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P03LogArgument = N3.frac (309979746793056142607274962318535372015921) (97719726097338346524619823830767751562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97719726097338346524619823830767751562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97719726097338346524619823830767751562499 rfl
  have hInt7 : (0 : Int) * 97719726097338346524619823830767751562500 < (309979746793056142607274962318535372015921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309979746793056142607274962318535372015920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G023082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G023082P03LogPositive.lo = N3.frac (158660011531) (137438953472) := rfl
  have hBridge10 : q11EdgeS000G023082P03LogPositive.hi = N3.frac (1269280092253) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G023082P03LogValue.lo = N3.frac (158660011531) (137438953472) := rfl
  have hBridge12 : q11EdgeS000G023082P03LogValue.hi = N3.frac (1269280092253) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (158660011531 : Int) * 137438953472 = (158660011531 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS000G023082P03LogPositive.lo = q11EdgeS000G023082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1269280092253 : Int) * 1099511627776 = (1269280092253 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G023082P03LogPositive.hi = q11EdgeS000G023082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G023082P03AtanMagnitude : Rat := ((185536260705477901613 : Rat) / 4300005993750000000)
def q11EdgeS000G023082P03AtanReduced : Rat := ((4300005993750000000 : Rat) / 185536260705477901613)
def q11EdgeS000G023082P03AtanRatio : Rat := ((4300005993750000000 : Rat) / 185536260705477901613)
def q11EdgeS000G023082P03AtanDown : Rat := ((25482385877 : Rat) / 1099511627776)
def q11EdgeS000G023082P03AtanUp : Rat := ((12741192939 : Rat) / 549755813888)
def q11EdgeS000G023082P03AtanIndex : Nat := 0
theorem q11EdgeS000G023082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G023082P03AtanArgument = q11EdgeS000G023082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G023082P03AtanArgument = N3.frac (185536260705477901613) (4300005993750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4300005993750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4300005993749999999 rfl
  have hInt5 : (0 : Int) * 4300005993750000000 ≤ (185536260705477901613 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185536260705477901613 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G023082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G023082P03AtanMagnitude = N3.frac (185536260705477901613) (4300005993750000000) := rfl
  have hInt8 : (4300005993750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4300005993750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (185536260705477901613 : Int) * 4300005993750000000 = (185536260705477901613 : Int) * 4300005993750000000 := rfl
  have hBridge11 : q11EdgeS000G023082P03AtanArgument = q11EdgeS000G023082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G023082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G023082P03AtanMagnitude = q11EdgeS000G023082P03AtanReduced := by
  have hBridge1 : q11EdgeS000G023082P03AtanMagnitude = N3.frac (185536260705477901613) (4300005993750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4300005993750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4300005993749999999 rfl
  have hInt5 : (1 : Int) * 4300005993750000000 < (185536260705477901613 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181236254711727901612 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G023082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4300005993750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (185536260705477901613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (185536260705477901613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4300005993750000000 * (185536260705477901613 : Int) = (4300005993750000000 : Int) * 1 * (185536260705477901613 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G023082P03AtanMagnitude) = N3.frac (4300005993750000000) (185536260705477901613) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G023082P03AtanReduced = N3.frac (4300005993750000000) (185536260705477901613) := rfl
  have hInt14 : (185536260705477901613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (185536260705477901613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4300005993750000000 : Int) * 185536260705477901613 = (4300005993750000000 : Int) * 185536260705477901613 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G023082P03AtanMagnitude) = q11EdgeS000G023082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G023082P03AtanIndex_exact : atIdx q11EdgeS000G023082P03AtanReduced = q11EdgeS000G023082P03AtanIndex := by
  have hBridge1 : q11EdgeS000G023082P03AtanReduced = N3.frac (4300005993750000000) (185536260705477901613) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (185536260705477901613 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 185536260705477901612 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (4300005993750000000 : Int) * 8 < (1 : Int) * 185536260705477901613 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151136212755477901612 rfl
  have hBridge13 : q11EdgeS000G023082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G023082P03AtanIndex]
theorem q11EdgeS000G023082P03AtanRatio_exact : (q11EdgeS000G023082P03AtanReduced - (q11EdgeS000G023082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G023082P03AtanReduced * ((q11EdgeS000G023082P03AtanIndex : Rat) / 4)) = q11EdgeS000G023082P03AtanRatio := by
  have hBridge1 : q11EdgeS000G023082P03AtanReduced = N3.frac (4300005993750000000) (185536260705477901613) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G023082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G023082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G023082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G023082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (185536260705477901613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (185536260705477901613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4300005993750000000 : Int) * 1 - (0 : Int) * 185536260705477901613) * (185536260705477901613 : Int) = (4300005993750000000 : Int) * 185536260705477901613 * 1 := rfl
  have hBridge16 : (q11EdgeS000G023082P03AtanReduced - ((q11EdgeS000G023082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (4300005993750000000) (185536260705477901613) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (185536260705477901613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4300005993750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 185536260705477901613 * 1 := rfl
  have hBridge22 : (q11EdgeS000G023082P03AtanReduced * ((q11EdgeS000G023082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G023082P03AtanReduced * ((q11EdgeS000G023082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (185536260705477901613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (185536260705477901613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4300005993750000000 : Int) * 1 * (185536260705477901613 : Int) = (4300005993750000000 : Int) * 185536260705477901613 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G023082P03AtanReduced - ((q11EdgeS000G023082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G023082P03AtanReduced * ((q11EdgeS000G023082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4300005993750000000) (185536260705477901613) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G023082P03AtanRatio = N3.frac (4300005993750000000) (185536260705477901613) := rfl
  have hInt35 : (185536260705477901613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (185536260705477901613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4300005993750000000 : Int) * 185536260705477901613 = (4300005993750000000 : Int) * 185536260705477901613 := rfl
  have hBridge38 : ((q11EdgeS000G023082P03AtanReduced - ((q11EdgeS000G023082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G023082P03AtanReduced * ((q11EdgeS000G023082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G023082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G023082P03AtanDown_exact : rdn q11EdgeS000G023082P03AtanRatio = q11EdgeS000G023082P03AtanDown := by
  have hBridge1 : q11EdgeS000G023082P03AtanRatio = N3.frac (4300005993750000000) (185536260705477901613) := rfl
  have hInt2 : 0 < (185536260705477901613 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (25482385877 : Int) * 185536260705477901613 ≤ (4300005993750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 161958845801293280399 rfl
  have hInt4 : (4300005993750000000 : Int) * 1099511627776 < ((25482385877 : Int)+1) * 185536260705477901613 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23577414904184621213 rfl
  have hBridge5 : (rdn q11EdgeS000G023082P03AtanRatio) = N3.frac (25482385877) 1099511627776 := root129_rdn_cert (25482385877 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G023082P03AtanDown = N3.frac (25482385877) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25482385877 : Int) * 1099511627776 = (25482385877 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G023082P03AtanRatio) = q11EdgeS000G023082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G023082P03AtanUp_exact : rup q11EdgeS000G023082P03AtanRatio = q11EdgeS000G023082P03AtanUp := by
  have hBridge1 : q11EdgeS000G023082P03AtanRatio = N3.frac (4300005993750000000) (185536260705477901613) := rfl
  have hInt2 : 0 < (185536260705477901613 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((25482385878 : Int)-1) * 185536260705477901613 < (4300005993750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161958845801293280398 rfl
  have hInt4 : (4300005993750000000 : Int) * 1099511627776 ≤ (25482385878 : Int) * 185536260705477901613 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23577414904184621214 rfl
  have hBridge5 : (rup q11EdgeS000G023082P03AtanRatio) = N3.frac (25482385878) 1099511627776 := root129_rup_cert (25482385878 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G023082P03AtanUp = N3.frac (12741192939) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25482385878 : Int) * 549755813888 = (12741192939 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G023082P03AtanRatio) = q11EdgeS000G023082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G023082P03AtanH0 : Rat := ((8945894350077379618090393298997972416746576786706569358150951205930683360180412767708180181739009752075094693491173462059453 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G023082P03AtanH1 : Rat := ((2466270248586277286382280918490193375136275223650627909649550428566162618581895355780976022972359003 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G023082P03AtanH2 : Rat := ((1223955442706873536093344657354034933057675711527818554295450401464305054413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G023082P03AtanH3 : Rat := ((144628242244437138336314902007252677081220028774799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G023082P03AtanH4 : Rat := ((13292339847851061960235775 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G023082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G023082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G023082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G023082P03AtanP1 : Rat := ((649351989984329059129 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G023082P03AtanP2 : Rat := ((421658006896608186720733211807782378238641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G023082P03AtanP3 : Rat := ((273804465871138472603539228241919847244188551578576499761603689 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G023082P03AtanP4 : Rat := ((177795474780020077155786330392331537557401752693081260397268875005376872993545526881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G023082P03AtanP5 : Rat := ((115451845358614626968654327293756779213570269583849617035829693107318978668238094252023114473601307946649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G023082P03AtanP6 : Rat := ((74968885530979432623140669440610775224863745624597959107501875395202380953877084324312701408657632582718271594249801098408721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G023082P03AtanH6_exact : hsum (-q11EdgeS000G023082P03AtanDown ^ 2) 6 0 = q11EdgeS000G023082P03AtanH6 := by
  have hBridge1 : q11EdgeS000G023082P03AtanDown = N3.frac (25482385877) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25482385877 : Int) * (25482385877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (649351989984329059129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082P03AtanDown * q11EdgeS000G023082P03AtanDown) = N3.frac (649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P03AtanDown ^ 2) = (q11EdgeS000G023082P03AtanDown * q11EdgeS000G023082P03AtanDown) := pow_two q11EdgeS000G023082P03AtanDown
  have hBridge8 : (q11EdgeS000G023082P03AtanDown ^ 2) = N3.frac (649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P03AtanDown ^ 2)) = N3.frac (-649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G023082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G023082P03AtanH5_exact : hsum (-q11EdgeS000G023082P03AtanDown ^ 2) 5 1 = q11EdgeS000G023082P03AtanH5 := by
  have hBridge1 : q11EdgeS000G023082P03AtanDown = N3.frac (25482385877) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25482385877 : Int) * (25482385877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (649351989984329059129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082P03AtanDown * q11EdgeS000G023082P03AtanDown) = N3.frac (649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P03AtanDown ^ 2) = (q11EdgeS000G023082P03AtanDown * q11EdgeS000G023082P03AtanDown) := pow_two q11EdgeS000G023082P03AtanDown
  have hBridge8 : (q11EdgeS000G023082P03AtanDown ^ 2) = N3.frac (649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P03AtanDown ^ 2)) = N3.frac (-649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-649351989984329059129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P03AtanDown ^ 2)) * q11EdgeS000G023082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G023082P03AtanDown ^ 2)) * q11EdgeS000G023082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G023082P03AtanDown ^ 2)) * q11EdgeS000G023082P03AtanH6)) = q11EdgeS000G023082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P03AtanDown ^ 2) 5 0 q11EdgeS000G023082P03AtanH6 q11EdgeS000G023082P03AtanH5 q11EdgeS000G023082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_eced5ce126fd73bf : q11EdgeS000G023082P03AtanH4 = N3.frac (13292339847851061960235775) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G023082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P03AtanH4_exact : hsum (-q11EdgeS000G023082P03AtanDown ^ 2) 4 2 = q11EdgeS000G023082P03AtanH4 := by
  have hBridge1 : q11EdgeS000G023082P03AtanDown = N3.frac (25482385877) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25482385877 : Int) * (25482385877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (649351989984329059129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082P03AtanDown * q11EdgeS000G023082P03AtanDown) = N3.frac (649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P03AtanDown ^ 2) = (q11EdgeS000G023082P03AtanDown * q11EdgeS000G023082P03AtanDown) := pow_two q11EdgeS000G023082P03AtanDown
  have hBridge8 : (q11EdgeS000G023082P03AtanDown ^ 2) = N3.frac (649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P03AtanDown ^ 2)) = N3.frac (-649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P03AtanH4 = N3.frac (13292339847851061960235775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eced5ce126fd73bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-649351989984329059129 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-649351989984329059129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P03AtanDown ^ 2)) * q11EdgeS000G023082P03AtanH5) = N3.frac (-649351989984329059129) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-649351989984329059129 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13292339847851061960235775 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G023082P03AtanDown ^ 2)) * q11EdgeS000G023082P03AtanH5)) = N3.frac (13292339847851061960235775) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13292339847851061960235775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13292339847851061960235775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G023082P03AtanDown ^ 2)) * q11EdgeS000G023082P03AtanH5)) = q11EdgeS000G023082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P03AtanDown ^ 2) 4 1 q11EdgeS000G023082P03AtanH5 q11EdgeS000G023082P03AtanH4 q11EdgeS000G023082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_053c95c5e693e13e : q11EdgeS000G023082P03AtanH3 = N3.frac (144628242244437138336314902007252677081220028774799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G023082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P03AtanH3_exact : hsum (-q11EdgeS000G023082P03AtanDown ^ 2) 3 3 = q11EdgeS000G023082P03AtanH3 := by
  have hBridge1 : q11EdgeS000G023082P03AtanDown = N3.frac (25482385877) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25482385877 : Int) * (25482385877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (649351989984329059129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082P03AtanDown * q11EdgeS000G023082P03AtanDown) = N3.frac (649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P03AtanDown ^ 2) = (q11EdgeS000G023082P03AtanDown * q11EdgeS000G023082P03AtanDown) := pow_two q11EdgeS000G023082P03AtanDown
  have hBridge8 : (q11EdgeS000G023082P03AtanDown ^ 2) = N3.frac (649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P03AtanDown ^ 2)) = N3.frac (-649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P03AtanH3 = N3.frac (144628242244437138336314902007252677081220028774799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_053c95c5e693e13e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P03AtanH4 = N3.frac (13292339847851061960235775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eced5ce126fd73bf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-649351989984329059129 : Int) * (13292339847851061960235775 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-8631407331750080835699490237048837816756139975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P03AtanDown ^ 2)) * q11EdgeS000G023082P03AtanH4) = N3.frac (-8631407331750080835699490237048837816756139975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-8631407331750080835699490237048837816756139975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144628242244437138336314902007252677081220028774799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G023082P03AtanDown ^ 2)) * q11EdgeS000G023082P03AtanH4)) = N3.frac (144628242244437138336314902007252677081220028774799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144628242244437138336314902007252677081220028774799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144628242244437138336314902007252677081220028774799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G023082P03AtanDown ^ 2)) * q11EdgeS000G023082P03AtanH4)) = q11EdgeS000G023082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P03AtanDown ^ 2) 3 2 q11EdgeS000G023082P03AtanH4 q11EdgeS000G023082P03AtanH3 q11EdgeS000G023082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a8476c212d1f146e : q11EdgeS000G023082P03AtanH2 = N3.frac (1223955442706873536093344657354034933057675711527818554295450401464305054413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G023082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P03AtanH2_exact : hsum (-q11EdgeS000G023082P03AtanDown ^ 2) 2 4 = q11EdgeS000G023082P03AtanH2 := by
  have hBridge1 : q11EdgeS000G023082P03AtanDown = N3.frac (25482385877) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25482385877 : Int) * (25482385877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (649351989984329059129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082P03AtanDown * q11EdgeS000G023082P03AtanDown) = N3.frac (649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P03AtanDown ^ 2) = (q11EdgeS000G023082P03AtanDown * q11EdgeS000G023082P03AtanDown) := pow_two q11EdgeS000G023082P03AtanDown
  have hBridge8 : (q11EdgeS000G023082P03AtanDown ^ 2) = N3.frac (649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P03AtanDown ^ 2)) = N3.frac (-649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P03AtanH2 = N3.frac (1223955442706873536093344657354034933057675711527818554295450401464305054413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a8476c212d1f146e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P03AtanH3 = N3.frac (144628242244437138336314902007252677081220028774799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_053c95c5e693e13e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-649351989984329059129 : Int) * (144628242244437138336314902007252677081220028774799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-93914636909360861576102132161519682154125801397076736564539206296090071 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P03AtanDown ^ 2)) * q11EdgeS000G023082P03AtanH3) = N3.frac (-93914636909360861576102132161519682154125801397076736564539206296090071) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-93914636909360861576102132161519682154125801397076736564539206296090071 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223955442706873536093344657354034933057675711527818554295450401464305054413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G023082P03AtanDown ^ 2)) * q11EdgeS000G023082P03AtanH3)) = N3.frac (1223955442706873536093344657354034933057675711527818554295450401464305054413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223955442706873536093344657354034933057675711527818554295450401464305054413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223955442706873536093344657354034933057675711527818554295450401464305054413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G023082P03AtanDown ^ 2)) * q11EdgeS000G023082P03AtanH3)) = q11EdgeS000G023082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P03AtanDown ^ 2) 2 3 q11EdgeS000G023082P03AtanH3 q11EdgeS000G023082P03AtanH2 q11EdgeS000G023082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e1368fed14983df4 : q11EdgeS000G023082P03AtanH1 = N3.frac (2466270248586277286382280918490193375136275223650627909649550428566162618581895355780976022972359003) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G023082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P03AtanH1_exact : hsum (-q11EdgeS000G023082P03AtanDown ^ 2) 1 5 = q11EdgeS000G023082P03AtanH1 := by
  have hBridge1 : q11EdgeS000G023082P03AtanDown = N3.frac (25482385877) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25482385877 : Int) * (25482385877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (649351989984329059129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082P03AtanDown * q11EdgeS000G023082P03AtanDown) = N3.frac (649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P03AtanDown ^ 2) = (q11EdgeS000G023082P03AtanDown * q11EdgeS000G023082P03AtanDown) := pow_two q11EdgeS000G023082P03AtanDown
  have hBridge8 : (q11EdgeS000G023082P03AtanDown ^ 2) = N3.frac (649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P03AtanDown ^ 2)) = N3.frac (-649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P03AtanH1 = N3.frac (2466270248586277286382280918490193375136275223650627909649550428566162618581895355780976022972359003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e1368fed14983df4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P03AtanH2 = N3.frac (1223955442706873536093344657354034933057675711527818554295450401464305054413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a8476c212d1f146e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-649351989984329059129 : Int) * (1223955442706873536093344657354034933057675711527818554295450401464305054413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-794777902373858783969152135639317229848499671306039639282628468501164694744479495545187439386277 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P03AtanDown ^ 2)) * q11EdgeS000G023082P03AtanH2) = N3.frac (-794777902373858783969152135639317229848499671306039639282628468501164694744479495545187439386277) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-794777902373858783969152135639317229848499671306039639282628468501164694744479495545187439386277 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466270248586277286382280918490193375136275223650627909649550428566162618581895355780976022972359003 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G023082P03AtanDown ^ 2)) * q11EdgeS000G023082P03AtanH2)) = N3.frac (2466270248586277286382280918490193375136275223650627909649550428566162618581895355780976022972359003) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466270248586277286382280918490193375136275223650627909649550428566162618581895355780976022972359003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466270248586277286382280918490193375136275223650627909649550428566162618581895355780976022972359003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G023082P03AtanDown ^ 2)) * q11EdgeS000G023082P03AtanH2)) = q11EdgeS000G023082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P03AtanDown ^ 2) 1 4 q11EdgeS000G023082P03AtanH2 q11EdgeS000G023082P03AtanH1 q11EdgeS000G023082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2d927bfa383ca44c : q11EdgeS000G023082P03AtanH0 = N3.frac (8945894350077379618090393298997972416746576786706569358150951205930683360180412767708180181739009752075094693491173462059453) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G023082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P03AtanH0_exact : hsum (-q11EdgeS000G023082P03AtanDown ^ 2) 0 6 = q11EdgeS000G023082P03AtanH0 := by
  have hBridge1 : q11EdgeS000G023082P03AtanDown = N3.frac (25482385877) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25482385877 : Int) * (25482385877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (649351989984329059129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082P03AtanDown * q11EdgeS000G023082P03AtanDown) = N3.frac (649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P03AtanDown ^ 2) = (q11EdgeS000G023082P03AtanDown * q11EdgeS000G023082P03AtanDown) := pow_two q11EdgeS000G023082P03AtanDown
  have hBridge8 : (q11EdgeS000G023082P03AtanDown ^ 2) = N3.frac (649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P03AtanDown ^ 2)) = N3.frac (-649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P03AtanH0 = N3.frac (8945894350077379618090393298997972416746576786706569358150951205930683360180412767708180181739009752075094693491173462059453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2d927bfa383ca44c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P03AtanH1 = N3.frac (2466270248586277286382280918490193375136275223650627909649550428566162618581895355780976022972359003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e1368fed14983df4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-649351989984329059129 : Int) * (2466270248586277286382280918490193375136275223650627909649550428566162618581895355780976022972359003 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1601477493758645067366631992463727805853785446690113807283464482660650107941971683540967376667833850309797394396602488387 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P03AtanDown ^ 2)) * q11EdgeS000G023082P03AtanH1) = N3.frac (-1601477493758645067366631992463727805853785446690113807283464482660650107941971683540967376667833850309797394396602488387) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1601477493758645067366631992463727805853785446690113807283464482660650107941971683540967376667833850309797394396602488387 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945894350077379618090393298997972416746576786706569358150951205930683360180412767708180181739009752075094693491173462059453 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G023082P03AtanDown ^ 2)) * q11EdgeS000G023082P03AtanH1)) = N3.frac (8945894350077379618090393298997972416746576786706569358150951205930683360180412767708180181739009752075094693491173462059453) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945894350077379618090393298997972416746576786706569358150951205930683360180412767708180181739009752075094693491173462059453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945894350077379618090393298997972416746576786706569358150951205930683360180412767708180181739009752075094693491173462059453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G023082P03AtanDown ^ 2)) * q11EdgeS000G023082P03AtanH1)) = q11EdgeS000G023082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P03AtanDown ^ 2) 0 5 q11EdgeS000G023082P03AtanH1 q11EdgeS000G023082P03AtanH0 q11EdgeS000G023082P03AtanH1_exact hBridge33
theorem q11EdgeS000G023082P03AtanP0_exact : (q11EdgeS000G023082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G023082P03AtanP0 := by
  have hBridge1 : q11EdgeS000G023082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G023082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_15a645b438687c53 : q11EdgeS000G023082P03AtanP1 = N3.frac (649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G023082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P03AtanP1_exact : (q11EdgeS000G023082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G023082P03AtanP1 := by
  have hBridge1 : q11EdgeS000G023082P03AtanP1 = N3.frac (649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_15a645b438687c53
  have hBridge2 : q11EdgeS000G023082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G023082P03AtanDown = N3.frac (25482385877) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25482385877 : Int) * (25482385877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (649351989984329059129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082P03AtanDown * q11EdgeS000G023082P03AtanDown) = N3.frac (649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P03AtanDown ^ 2) = (q11EdgeS000G023082P03AtanDown * q11EdgeS000G023082P03AtanDown) := pow_two q11EdgeS000G023082P03AtanDown
  have hBridge10 : (q11EdgeS000G023082P03AtanDown ^ 2) = N3.frac (649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (649351989984329059129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (649351989984329059129 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P03AtanP0 * (q11EdgeS000G023082P03AtanDown ^ 2)) = N3.frac (649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (649351989984329059129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (649351989984329059129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P03AtanP0 * (q11EdgeS000G023082P03AtanDown ^ 2)) = q11EdgeS000G023082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P03AtanDown ^ 2) 0 q11EdgeS000G023082P03AtanP0 q11EdgeS000G023082P03AtanP1 q11EdgeS000G023082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f28a5a695a82ee97 : q11EdgeS000G023082P03AtanP2 = N3.frac (421658006896608186720733211807782378238641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G023082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P03AtanP2_exact : (q11EdgeS000G023082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G023082P03AtanP2 := by
  have hBridge1 : q11EdgeS000G023082P03AtanP2 = N3.frac (421658006896608186720733211807782378238641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f28a5a695a82ee97
  have hBridge2 : q11EdgeS000G023082P03AtanP1 = N3.frac (649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_15a645b438687c53
  have hBridge3 : q11EdgeS000G023082P03AtanDown = N3.frac (25482385877) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25482385877 : Int) * (25482385877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (649351989984329059129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082P03AtanDown * q11EdgeS000G023082P03AtanDown) = N3.frac (649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P03AtanDown ^ 2) = (q11EdgeS000G023082P03AtanDown * q11EdgeS000G023082P03AtanDown) := pow_two q11EdgeS000G023082P03AtanDown
  have hBridge10 : (q11EdgeS000G023082P03AtanDown ^ 2) = N3.frac (649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (649351989984329059129 : Int) * (649351989984329059129 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (421658006896608186720733211807782378238641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P03AtanP1 * (q11EdgeS000G023082P03AtanDown ^ 2)) = N3.frac (421658006896608186720733211807782378238641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (421658006896608186720733211807782378238641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (421658006896608186720733211807782378238641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P03AtanP1 * (q11EdgeS000G023082P03AtanDown ^ 2)) = q11EdgeS000G023082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P03AtanDown ^ 2) 1 q11EdgeS000G023082P03AtanP1 q11EdgeS000G023082P03AtanP2 q11EdgeS000G023082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_924992a4255e4931 : q11EdgeS000G023082P03AtanP3 = N3.frac (273804465871138472603539228241919847244188551578576499761603689) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G023082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P03AtanP3_exact : (q11EdgeS000G023082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G023082P03AtanP3 := by
  have hBridge1 : q11EdgeS000G023082P03AtanP3 = N3.frac (273804465871138472603539228241919847244188551578576499761603689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_924992a4255e4931
  have hBridge2 : q11EdgeS000G023082P03AtanP2 = N3.frac (421658006896608186720733211807782378238641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f28a5a695a82ee97
  have hBridge3 : q11EdgeS000G023082P03AtanDown = N3.frac (25482385877) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25482385877 : Int) * (25482385877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (649351989984329059129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082P03AtanDown * q11EdgeS000G023082P03AtanDown) = N3.frac (649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P03AtanDown ^ 2) = (q11EdgeS000G023082P03AtanDown * q11EdgeS000G023082P03AtanDown) := pow_two q11EdgeS000G023082P03AtanDown
  have hBridge10 : (q11EdgeS000G023082P03AtanDown ^ 2) = N3.frac (649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (421658006896608186720733211807782378238641 : Int) * (649351989984329059129 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (273804465871138472603539228241919847244188551578576499761603689 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P03AtanP2 * (q11EdgeS000G023082P03AtanDown ^ 2)) = N3.frac (273804465871138472603539228241919847244188551578576499761603689) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (273804465871138472603539228241919847244188551578576499761603689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (273804465871138472603539228241919847244188551578576499761603689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P03AtanP2 * (q11EdgeS000G023082P03AtanDown ^ 2)) = q11EdgeS000G023082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P03AtanDown ^ 2) 2 q11EdgeS000G023082P03AtanP2 q11EdgeS000G023082P03AtanP3 q11EdgeS000G023082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_34a4dd6ddedb8ac4 : q11EdgeS000G023082P03AtanP4 = N3.frac (177795474780020077155786330392331537557401752693081260397268875005376872993545526881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G023082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P03AtanP4_exact : (q11EdgeS000G023082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G023082P03AtanP4 := by
  have hBridge1 : q11EdgeS000G023082P03AtanP4 = N3.frac (177795474780020077155786330392331537557401752693081260397268875005376872993545526881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_34a4dd6ddedb8ac4
  have hBridge2 : q11EdgeS000G023082P03AtanP3 = N3.frac (273804465871138472603539228241919847244188551578576499761603689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_924992a4255e4931
  have hBridge3 : q11EdgeS000G023082P03AtanDown = N3.frac (25482385877) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25482385877 : Int) * (25482385877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (649351989984329059129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082P03AtanDown * q11EdgeS000G023082P03AtanDown) = N3.frac (649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P03AtanDown ^ 2) = (q11EdgeS000G023082P03AtanDown * q11EdgeS000G023082P03AtanDown) := pow_two q11EdgeS000G023082P03AtanDown
  have hBridge10 : (q11EdgeS000G023082P03AtanDown ^ 2) = N3.frac (649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (273804465871138472603539228241919847244188551578576499761603689 : Int) * (649351989984329059129 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (177795474780020077155786330392331537557401752693081260397268875005376872993545526881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P03AtanP3 * (q11EdgeS000G023082P03AtanDown ^ 2)) = N3.frac (177795474780020077155786330392331537557401752693081260397268875005376872993545526881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (177795474780020077155786330392331537557401752693081260397268875005376872993545526881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (177795474780020077155786330392331537557401752693081260397268875005376872993545526881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P03AtanP3 * (q11EdgeS000G023082P03AtanDown ^ 2)) = q11EdgeS000G023082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P03AtanDown ^ 2) 3 q11EdgeS000G023082P03AtanP3 q11EdgeS000G023082P03AtanP4 q11EdgeS000G023082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_66af4daa4f267b5c : q11EdgeS000G023082P03AtanP5 = N3.frac (115451845358614626968654327293756779213570269583849617035829693107318978668238094252023114473601307946649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G023082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P03AtanP5_exact : (q11EdgeS000G023082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G023082P03AtanP5 := by
  have hBridge1 : q11EdgeS000G023082P03AtanP5 = N3.frac (115451845358614626968654327293756779213570269583849617035829693107318978668238094252023114473601307946649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_66af4daa4f267b5c
  have hBridge2 : q11EdgeS000G023082P03AtanP4 = N3.frac (177795474780020077155786330392331537557401752693081260397268875005376872993545526881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_34a4dd6ddedb8ac4
  have hBridge3 : q11EdgeS000G023082P03AtanDown = N3.frac (25482385877) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25482385877 : Int) * (25482385877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (649351989984329059129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082P03AtanDown * q11EdgeS000G023082P03AtanDown) = N3.frac (649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P03AtanDown ^ 2) = (q11EdgeS000G023082P03AtanDown * q11EdgeS000G023082P03AtanDown) := pow_two q11EdgeS000G023082P03AtanDown
  have hBridge10 : (q11EdgeS000G023082P03AtanDown ^ 2) = N3.frac (649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (177795474780020077155786330392331537557401752693081260397268875005376872993545526881 : Int) * (649351989984329059129 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (115451845358614626968654327293756779213570269583849617035829693107318978668238094252023114473601307946649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P03AtanP4 * (q11EdgeS000G023082P03AtanDown ^ 2)) = N3.frac (115451845358614626968654327293756779213570269583849617035829693107318978668238094252023114473601307946649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (115451845358614626968654327293756779213570269583849617035829693107318978668238094252023114473601307946649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (115451845358614626968654327293756779213570269583849617035829693107318978668238094252023114473601307946649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P03AtanP4 * (q11EdgeS000G023082P03AtanDown ^ 2)) = q11EdgeS000G023082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P03AtanDown ^ 2) 4 q11EdgeS000G023082P03AtanP4 q11EdgeS000G023082P03AtanP5 q11EdgeS000G023082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_328a265b5dc4f5c1 : q11EdgeS000G023082P03AtanP6 = N3.frac (74968885530979432623140669440610775224863745624597959107501875395202380953877084324312701408657632582718271594249801098408721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G023082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P03AtanP6_exact : (q11EdgeS000G023082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G023082P03AtanP6 := by
  have hBridge1 : q11EdgeS000G023082P03AtanP6 = N3.frac (74968885530979432623140669440610775224863745624597959107501875395202380953877084324312701408657632582718271594249801098408721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_328a265b5dc4f5c1
  have hBridge2 : q11EdgeS000G023082P03AtanP5 = N3.frac (115451845358614626968654327293756779213570269583849617035829693107318978668238094252023114473601307946649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_66af4daa4f267b5c
  have hBridge3 : q11EdgeS000G023082P03AtanDown = N3.frac (25482385877) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25482385877 : Int) * (25482385877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (649351989984329059129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082P03AtanDown * q11EdgeS000G023082P03AtanDown) = N3.frac (649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P03AtanDown ^ 2) = (q11EdgeS000G023082P03AtanDown * q11EdgeS000G023082P03AtanDown) := pow_two q11EdgeS000G023082P03AtanDown
  have hBridge10 : (q11EdgeS000G023082P03AtanDown ^ 2) = N3.frac (649351989984329059129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (115451845358614626968654327293756779213570269583849617035829693107318978668238094252023114473601307946649 : Int) * (649351989984329059129 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (74968885530979432623140669440610775224863745624597959107501875395202380953877084324312701408657632582718271594249801098408721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P03AtanP5 * (q11EdgeS000G023082P03AtanDown ^ 2)) = N3.frac (74968885530979432623140669440610775224863745624597959107501875395202380953877084324312701408657632582718271594249801098408721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74968885530979432623140669440610775224863745624597959107501875395202380953877084324312701408657632582718271594249801098408721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (74968885530979432623140669440610775224863745624597959107501875395202380953877084324312701408657632582718271594249801098408721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P03AtanP5 * (q11EdgeS000G023082P03AtanDown ^ 2)) = q11EdgeS000G023082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P03AtanDown ^ 2) 5 q11EdgeS000G023082P03AtanP5 q11EdgeS000G023082P03AtanP6 q11EdgeS000G023082P03AtanP5_exact hBridge19
def q11EdgeS000G023082P03AtanSeries : QI := ⟨((275590032435548667551706971639314881346944886637013616677146218656657603623509222994291498108939874952584080555485034439889307028841464754823006416916042398271 : Rat) / (3465 * 2 ^ 520)), ((275590032446365526279570267449066930008423131925531015116579539049501680853869653234551948466934631663523698866772783076689213113337123416938404624790441772481 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS000G023082P03AtanShifted : QI := ⟨((275590032435548667551706971639314881346944886637013616677146218656657603623509222994291498108939874952584080555485034439889307028841464754823006416916042398271 : Rat) / (3465 * 2 ^ 520)), ((275590032446365526279570267449066930008423131925531015116579539049501680853869653234551948466934631663523698866772783076689213113337123416938404624790441772481 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS000G023082P03AtanPositive : QI := ⟨((351072352337205136294436736536008409989610626085696491868124534023119325197019535517777722537823340464517341481292727372457130619673593685906913739630193994463018904363995139 : Rat) / (66089630126953125 * 2 ^ 520)), ((351072352337411451502630126534265731448761111333509906769553325139458731407713657259176633407119928451700936970766405936896727470677705197039382295632275766337187729896370173 : Rat) / (66089630126953125 * 2 ^ 520))⟩
def q11EdgeS000G023082P03AtanValue : QI := ⟨((850815500647 : Rat) / 549755813888), ((106351937581 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_00a4c61293bc32f5 : q11EdgeS000G023082P03AtanSeries.lo = N3.frac (275590032435548667551706971639314881346944886637013616677146218656657603623509222994291498108939874952584080555485034439889307028841464754823006416916042398271) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_86e3f0964e7b4458 : q11EdgeS000G023082P03AtanSeries.hi = N3.frac (275590032446365526279570267449066930008423131925531015116579539049501680853869653234551948466934631663523698866772783076689213113337123416938404624790441772481) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P03AtanSeries_exact : atser q11EdgeS000G023082P03AtanRatio = q11EdgeS000G023082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G023082P03AtanRatio q11EdgeS000G023082P03AtanDown q11EdgeS000G023082P03AtanUp q11EdgeS000G023082P03AtanH0 q11EdgeS000G023082P03AtanP6 q11EdgeS000G023082P03AtanSeries
    q11EdgeS000G023082P03AtanDown_exact q11EdgeS000G023082P03AtanUp_exact q11EdgeS000G023082P03AtanH0_exact q11EdgeS000G023082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P03AtanDown = N3.frac (25482385877) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G023082P03AtanUp = N3.frac (12741192939) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G023082P03AtanH0 = N3.frac (8945894350077379618090393298997972416746576786706569358150951205930683360180412767708180181739009752075094693491173462059453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2d927bfa383ca44c
  have hBridge7 : q11EdgeS000G023082P03AtanP6 = N3.frac (74968885530979432623140669440610775224863745624597959107501875395202380953877084324312701408657632582718271594249801098408721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_328a265b5dc4f5c1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (25482385877 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25482385877 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G023082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (25482385877 : Int) * (8945894350077379618090393298997972416746576786706569358150951205930683360180412767708180181739009752075094693491173462059453 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (227962731843545912237194291911761370564138526597667524355266753844124164298420254483877412320517435406243664460857122453741000461545281 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G023082P03AtanDown * q11EdgeS000G023082P03AtanH0) = N3.frac (227962731843545912237194291911761370564138526597667524355266753844124164298420254483877412320517435406243664460857122453741000461545281) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (25482385877 : Int) * (74968885530979432623140669440610775224863745624597959107501875395202380953877084324312701408657632582718271594249801098408721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1910386069869059939853392858337745508844089410753575576964029314321718945975851201979804070107695262054115118343161405920149479184033317 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G023082P03AtanDown * q11EdgeS000G023082P03AtanP6) = N3.frac (1910386069869059939853392858337745508844089410753575576964029314321718945975851201979804070107695262054115118343161405920149479184033317) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1910386069869059939853392858337745508844089410753575576964029314321718945975851201979804070107695262054115118343161405920149479184033317 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (146952774605312303065645604487518885295699185442582736689540716486286072767373169383061851546745789388778086026397031224626883014156409 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G023082P03AtanDown * q11EdgeS000G023082P03AtanP6) / (13 : Rat)) = N3.frac (146952774605312303065645604487518885295699185442582736689540716486286072767373169383061851546745789388778086026397031224626883014156409) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((227962731843545912237194291911761370564138526597667524355266753844124164298420254483877412320517435406243664460857122453741000461545281 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (146952774605312303065645604487518885295699185442582736689540716486286072767373169383061851546745789388778086026397031224626883014156409 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (275590032435548667551706971639314881346944886637013616677146218656657603623509222994291498108939874952584080555485034439889307028841464754823006416916042398271 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G023082P03AtanDown * q11EdgeS000G023082P03AtanH0) - ((q11EdgeS000G023082P03AtanDown * q11EdgeS000G023082P03AtanP6) / (13 : Rat))) = N3.frac (275590032435548667551706971639314881346944886637013616677146218656657603623509222994291498108939874952584080555485034439889307028841464754823006416916042398271) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((227962731843545912237194291911761370564138526597667524355266753844124164298420254483877412320517435406243664460857122453741000461545281 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (146952774605312303065645604487518885295699185442582736689540716486286072767373169383061851546745789388778086026397031224626883014156409 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (275590032435548667552725354367329695607189810676112122552245414011774701988767740159541460593217771016408699186703982760353539165004396181209670716204146312641 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G023082P03AtanDown * q11EdgeS000G023082P03AtanH0) + ((q11EdgeS000G023082P03AtanDown * q11EdgeS000G023082P03AtanP6) / (13 : Rat))) = N3.frac (275590032435548667552725354367329695607189810676112122552245414011774701988767740159541460593217771016408699186703982760353539165004396181209670716204146312641) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12741192939 : Int) * 1099511627776 - (25482385877 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G023082P03AtanUp - q11EdgeS000G023082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((275590032435548667552725354367329695607189810676112122552245414011774701988767740159541460593217771016408699186703982760353539165004396181209670716204146312641 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (275590032446365526279570267449066930008423131925531015116579539049501680853869653234551948466934631663523698866772783076689213113337123416938404624790441772481 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G023082P03AtanDown * q11EdgeS000G023082P03AtanH0) + ((q11EdgeS000G023082P03AtanDown * q11EdgeS000G023082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G023082P03AtanUp - q11EdgeS000G023082P03AtanDown)) = N3.frac (275590032446365526279570267449066930008423131925531015116579539049501680853869653234551948466934631663523698866772783076689213113337123416938404624790441772481) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G023082P03AtanSeries.lo = N3.frac (275590032435548667551706971639314881346944886637013616677146218656657603623509222994291498108939874952584080555485034439889307028841464754823006416916042398271) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00a4c61293bc32f5
  have hBridge52 : q11EdgeS000G023082P03AtanSeries.hi = N3.frac (275590032446365526279570267449066930008423131925531015116579539049501680853869653234551948466934631663523698866772783076689213113337123416938404624790441772481) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86e3f0964e7b4458
  have hInt53 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (275590032435548667551706971639314881346944886637013616677146218656657603623509222994291498108939874952584080555485034439889307028841464754823006416916042398271 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (275590032435548667551706971639314881346944886637013616677146218656657603623509222994291498108939874952584080555485034439889307028841464754823006416916042398271 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G023082P03AtanDown * q11EdgeS000G023082P03AtanH0) - ((q11EdgeS000G023082P03AtanDown * q11EdgeS000G023082P03AtanP6) / (13 : Rat))) = q11EdgeS000G023082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (275590032446365526279570267449066930008423131925531015116579539049501680853869653234551948466934631663523698866772783076689213113337123416938404624790441772481 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (275590032446365526279570267449066930008423131925531015116579539049501680853869653234551948466934631663523698866772783076689213113337123416938404624790441772481 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G023082P03AtanDown * q11EdgeS000G023082P03AtanH0) + ((q11EdgeS000G023082P03AtanDown * q11EdgeS000G023082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G023082P03AtanUp - q11EdgeS000G023082P03AtanDown)) = q11EdgeS000G023082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c3d8ba5e974b1cee : q11EdgeS000G023082P03AtanShifted.lo = N3.frac (275590032435548667551706971639314881346944886637013616677146218656657603623509222994291498108939874952584080555485034439889307028841464754823006416916042398271) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c7ab1cfc3d7b037c : q11EdgeS000G023082P03AtanShifted.hi = N3.frac (275590032446365526279570267449066930008423131925531015116579539049501680853869653234551948466934631663523698866772783076689213113337123416938404624790441772481) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P03AtanShifted_exact : atanS q11EdgeS000G023082P03AtanReduced = q11EdgeS000G023082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G023082P03AtanReduced q11EdgeS000G023082P03AtanRatio q11EdgeS000G023082P03AtanIndex q11EdgeS000G023082P03AtanSeries q11EdgeS000G023082P03AtanShifted
    q11EdgeS000G023082P03AtanIndex_exact q11EdgeS000G023082P03AtanRatio_exact q11EdgeS000G023082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P03AtanSeries.lo = N3.frac (275590032435548667551706971639314881346944886637013616677146218656657603623509222994291498108939874952584080555485034439889307028841464754823006416916042398271) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00a4c61293bc32f5
  have hBridge5 : q11EdgeS000G023082P03AtanSeries.hi = N3.frac (275590032446365526279570267449066930008423131925531015116579539049501680853869653234551948466934631663523698866772783076689213113337123416938404624790441772481) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86e3f0964e7b4458
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (275590032435548667551706971639314881346944886637013616677146218656657603623509222994291498108939874952584080555485034439889307028841464754823006416916042398271 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (275590032435548667551706971639314881346944886637013616677146218656657603623509222994291498108939874952584080555485034439889307028841464754823006416916042398271 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G023082P03AtanSeries.lo) = N3.frac (275590032435548667551706971639314881346944886637013616677146218656657603623509222994291498108939874952584080555485034439889307028841464754823006416916042398271) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (275590032446365526279570267449066930008423131925531015116579539049501680853869653234551948466934631663523698866772783076689213113337123416938404624790441772481 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (275590032446365526279570267449066930008423131925531015116579539049501680853869653234551948466934631663523698866772783076689213113337123416938404624790441772481 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G023082P03AtanSeries.hi) = N3.frac (275590032446365526279570267449066930008423131925531015116579539049501680853869653234551948466934631663523698866772783076689213113337123416938404624790441772481) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G023082P03AtanShifted.lo = N3.frac (275590032435548667551706971639314881346944886637013616677146218656657603623509222994291498108939874952584080555485034439889307028841464754823006416916042398271) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c3d8ba5e974b1cee
  have hBridge17 : q11EdgeS000G023082P03AtanShifted.hi = N3.frac (275590032446365526279570267449066930008423131925531015116579539049501680853869653234551948466934631663523698866772783076689213113337123416938404624790441772481) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7ab1cfc3d7b037c
  have hInt18 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (275590032435548667551706971639314881346944886637013616677146218656657603623509222994291498108939874952584080555485034439889307028841464754823006416916042398271 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (275590032435548667551706971639314881346944886637013616677146218656657603623509222994291498108939874952584080555485034439889307028841464754823006416916042398271 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G023082P03AtanSeries.lo) = q11EdgeS000G023082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (275590032446365526279570267449066930008423131925531015116579539049501680853869653234551948466934631663523698866772783076689213113337123416938404624790441772481 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (275590032446365526279570267449066930008423131925531015116579539049501680853869653234551948466934631663523698866772783076689213113337123416938404624790441772481 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G023082P03AtanSeries.hi) = q11EdgeS000G023082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G023082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c792260e81b60a97 : q11EdgeS000G023082P03AtanPositive.lo = N3.frac (351072352337205136294436736536008409989610626085696491868124534023119325197019535517777722537823340464517341481292727372457130619673593685906913739630193994463018904363995139) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5de21d4919169ab4 : q11EdgeS000G023082P03AtanPositive.hi = N3.frac (351072352337411451502630126534265731448761111333509906769553325139458731407713657259176633407119928451700936970766405936896727470677705197039382295632275766337187729896370173) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P03AtanPositive_exact : atanP q11EdgeS000G023082P03AtanMagnitude = q11EdgeS000G023082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G023082P03AtanMagnitude q11EdgeS000G023082P03AtanReduced q11EdgeS000G023082P03AtanShifted q11EdgeS000G023082P03AtanPositive
    q11EdgeS000G023082P03AtanReduced_exact q11EdgeS000G023082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P03AtanMagnitude = N3.frac (185536260705477901613) (4300005993750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4300005993750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4300005993749999999 rfl
  have hInt7 : (1 : Int) * 4300005993750000000 < (185536260705477901613 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181236254711727901612 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G023082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G023082P03AtanShifted.lo = N3.frac (275590032435548667551706971639314881346944886637013616677146218656657603623509222994291498108939874952584080555485034439889307028841464754823006416916042398271) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c3d8ba5e974b1cee
  have hBridge24 : q11EdgeS000G023082P03AtanShifted.hi = N3.frac (275590032446365526279570267449066930008423131925531015116579539049501680853869653234551948466934631663523698866772783076689213113337123416938404624790441772481) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7ab1cfc3d7b037c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (275590032446365526279570267449066930008423131925531015116579539049501680853869653234551948466934631663523698866772783076689213113337123416938404624790441772481 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (351072352337205136294436736536008409989610626085696491868124534023119325197019535517777722537823340464517341481292727372457130619673593685906913739630193994463018904363995139 : Int) * 100000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G023082P03AtanShifted.hi) = N3.frac (351072352337205136294436736536008409989610626085696491868124534023119325197019535517777722537823340464517341481292727372457130619673593685906913739630193994463018904363995139) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (275590032435548667551706971639314881346944886637013616677146218656657603623509222994291498108939874952584080555485034439889307028841464754823006416916042398271 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (351072352337411451502630126534265731448761111333509906769553325139458731407713657259176633407119928451700936970766405936896727470677705197039382295632275766337187729896370173 : Int) * 200000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G023082P03AtanShifted.lo) = N3.frac (351072352337411451502630126534265731448761111333509906769553325139458731407713657259176633407119928451700936970766405936896727470677705197039382295632275766337187729896370173) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G023082P03AtanPositive.lo = N3.frac (351072352337205136294436736536008409989610626085696491868124534023119325197019535517777722537823340464517341481292727372457130619673593685906913739630193994463018904363995139) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c792260e81b60a97
  have hBridge46 : q11EdgeS000G023082P03AtanPositive.hi = N3.frac (351072352337411451502630126534265731448761111333509906769553325139458731407713657259176633407119928451700936970766405936896727470677705197039382295632275766337187729896370173) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5de21d4919169ab4
  have hInt47 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (351072352337205136294436736536008409989610626085696491868124534023119325197019535517777722537823340464517341481292727372457130619673593685906913739630193994463018904363995139 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (351072352337205136294436736536008409989610626085696491868124534023119325197019535517777722537823340464517341481292727372457130619673593685906913739630193994463018904363995139 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G023082P03AtanShifted.hi) = q11EdgeS000G023082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (351072352337411451502630126534265731448761111333509906769553325139458731407713657259176633407119928451700936970766405936896727470677705197039382295632275766337187729896370173 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (351072352337411451502630126534265731448761111333509906769553325139458731407713657259176633407119928451700936970766405936896727470677705197039382295632275766337187729896370173 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G023082P03AtanShifted.lo) = q11EdgeS000G023082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G023082P03AtanValue_exact : atanI q11EdgeS000G023082P03AtanArgument = q11EdgeS000G023082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G023082P03AtanArgument q11EdgeS000G023082P03AtanMagnitude q11EdgeS000G023082P03AtanPositive q11EdgeS000G023082P03AtanValue
    q11EdgeS000G023082P03AtanMagnitude_exact q11EdgeS000G023082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P03AtanArgument = N3.frac (185536260705477901613) (4300005993750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4300005993750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4300005993749999999 rfl
  have hInt7 : (0 : Int) * 4300005993750000000 ≤ (185536260705477901613 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185536260705477901613 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G023082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G023082P03AtanPositive.lo = N3.frac (351072352337205136294436736536008409989610626085696491868124534023119325197019535517777722537823340464517341481292727372457130619673593685906913739630193994463018904363995139) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c792260e81b60a97
  have hBridge10 : q11EdgeS000G023082P03AtanPositive.hi = N3.frac (351072352337411451502630126534265731448761111333509906769553325139458731407713657259176633407119928451700936970766405936896727470677705197039382295632275766337187729896370173) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5de21d4919169ab4
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1701631001294 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) ≤ (351072352337205136294436736536008409989610626085696491868124534023119325197019535517777722537823340464517341481292727372457130619673593685906913739630193994463018904363995139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 192204543577729553687946145779113698802690367642609812753669516444327481401430307675142024057710628743972679347692212011002863827114811104163034672147372316365288441380864 rfl
  have hInt13 : (351072352337205136294436736536008409989610626085696491868124534023119325197019535517777722537823340464517341481292727372457130619673593685906913739630193994463018904363995139 : Int) * 1099511627776 < ((1701631001294 : Int)+1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 226653764583624902038226099844373507549810603423141780098438422292617744609442516345735475374127447461812474530692220708927753014802742927491503927271609427683634711558619135 rfl
  have hBridge14 : (rdn q11EdgeS000G023082P03AtanPositive.lo) = N3.frac (1701631001294) 1099511627776 := root129_rdn_cert (1701631001294 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1701631001296 : Int)-1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) < (351072352337411451502630126534265731448761111333509906769553325139458731407713657259176633407119928451700936970766405936896727470677705197039382295632275766337187729896370173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 192205812033667149279221015872017413791959576082928379790290920960070110785700908095162536915054933723317362887822167806634659076904247493639910754050180452188709084725247 rfl
  have hInt17 : (351072352337411451502630126534265731448761111333509906769553325139458731407713657259176633407119928451700936970766405936896727470677705197039382295632275766337187729896370173 : Int) * 1099511627776 ≤ (1701631001296 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 226653763315168964442634824974280603834821334214701461531401800888102001980058245745315454861270103156833129847152090753132121219552953491102027051189706619547811290915274752 rfl
  have hBridge18 : (rup q11EdgeS000G023082P03AtanPositive.hi) = N3.frac (1701631001296) 1099511627776 := root129_rup_cert (1701631001296 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G023082P03AtanValue.lo = N3.frac (850815500647) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G023082P03AtanValue.hi = N3.frac (106351937581) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1701631001294 : Int) * 549755813888 = (850815500647 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G023082P03AtanPositive.lo) = q11EdgeS000G023082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1701631001296 : Int) * 68719476736 = (106351937581 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G023082P03AtanPositive.hi) = q11EdgeS000G023082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G023082P03 : EV := ⟨⟨((-94689444911 : Rat) / 137438953472), ((-378757779641 : Rat) / 549755813888)⟩, ⟨((158660011531 : Rat) / 274877906944), ((1269280092253 : Rat) / 2199023255552)⟩, ⟨((850815500647 : Rat) / 549755813888), ((106351937581 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS000G023082P03AtU_exact : edge q11EdgeS000G023082P03U q11EdgeS000G023082Y = q11EdgeS000G023082P03 := by
  refine q11Edge082_exact q11EdgeS000G023082P03U q11EdgeS000G023082Y q11EdgeS000G023082P03LogArgument q11EdgeS000G023082P03AtanArgument q11EdgeS000G023082P03LogValue q11EdgeS000G023082P03AtanValue q11EdgeS000G023082P03
    q11EdgeS000G023082P03LogArgument_exact q11EdgeS000G023082P03AtanArgument_exact q11EdgeS000G023082P03LogValue_exact q11EdgeS000G023082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P03U = N3.frac (556608782116433704839) (312601545257438461250) := rfl
  have hBridge5 : q11EdgeS000G023082Y = N3.frac (10320014385000000) (250081236205950769) := rfl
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
  have hInt17 : 0 < (312601545257438461250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312601545257438461249 rfl
  have hInt18 : (0 : Int) * 312601545257438461250 ≤ (556608782116433704839 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556608782116433704839 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G023082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250081236205950769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250081236205950768 rfl
  have hInt22 : (0 : Int) * 250081236205950769 ≤ (10320014385000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10320014385000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G023082P03LogValue.lo = N3.frac (158660011531) (137438953472) := rfl
  have hBridge25 : q11EdgeS000G023082P03LogValue.hi = N3.frac (1269280092253) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (158660011531 : Int) * (274877906944 : Int) = (158660011531 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P03LogValue.lo) = N3.frac (158660011531) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1269280092253 : Int) * (2199023255552 : Int) = (1269280092253 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P03LogValue.hi) = N3.frac (1269280092253) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G023082P03AtanValue.lo = N3.frac (850815500647) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G023082P03AtanValue.hi = N3.frac (106351937581) (68719476736) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((158660011531 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-116217895413 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P03LogValue.lo) - (1 : Rat)) = N3.frac (-116217895413) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312601545257438461250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (85927258467824773875284049920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (556608782116433704839 : Int) * (-116217895413 : Int) * (85927258467824773875284049920000 : Int) = (-64687901225964997097527014003507 : Int) * 312601545257438461250 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS000G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P03LogValue.lo) - (1 : Rat))) = N3.frac (-64687901225964997097527014003507) (85927258467824773875284049920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2148181461695619346882101248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10320014385000000 : Int) * (850815500647 : Int) * (2148181461695619346882101248 : Int) = (137194190713406512610859375 : Int) * 250081236205950769 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G023082Y * q11EdgeS000G023082P03AtanValue.lo) = N3.frac (137194190713406512610859375) (2148181461695619346882101248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (85927258467824773875284049920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2148181461695619346882101248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (85927258467824773875284049920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-64687901225964997097527014003507 : Int) * 2148181461695619346882101248 + (137194190713406512610859375 : Int) * 85927258467824773875284049920000) * (85927258467824773875284049920000 : Int) = (-59200133597428736593092639003507 : Int) * 85927258467824773875284049920000 * 2148181461695619346882101248 := rfl
  have hBridge57 : ((q11EdgeS000G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P03AtanValue.lo)) = N3.frac (-59200133597428736593092639003507) (85927258467824773875284049920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1269280092253 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-929743163299 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P03LogValue.hi) - (1 : Rat)) = N3.frac (-929743163299) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312601545257438461250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687418067742598191002272399360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (556608782116433704839 : Int) * (-929743163299 : Int) * (687418067742598191002272399360000 : Int) = (-517503209804936932869633943503861 : Int) * 312601545257438461250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P03LogValue.hi) - (1 : Rat))) = N3.frac (-517503209804936932869633943503861) (687418067742598191002272399360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (268522682711952418360262656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10320014385000000 : Int) * (106351937581 : Int) * (268522682711952418360262656 : Int) = (17149273839195970354453125 : Int) * 250081236205950769 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS000G023082Y * q11EdgeS000G023082P03AtanValue.hi) = N3.frac (17149273839195970354453125) (268522682711952418360262656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687418067742598191002272399360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (268522682711952418360262656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687418067742598191002272399360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-517503209804936932869633943503861 : Int) * 268522682711952418360262656 + (17149273839195970354453125 : Int) * 687418067742598191002272399360000) * (687418067742598191002272399360000 : Int) = (-473601068776595248762233943503861 : Int) * 687418067742598191002272399360000 * 268522682711952418360262656 := rfl
  have hBridge77 : ((q11EdgeS000G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P03AtanValue.hi)) = N3.frac (-473601068776595248762233943503861) (687418067742598191002272399360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (85927258467824773875284049920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-757515559288 : Int) * 85927258467824773875284049920000 ≤ (-59200133597428736593092639003507 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73280675287504166304983514349568 rfl
  have hInt80 : (-59200133597428736593092639003507 : Int) * 1099511627776 < ((-757515559288 : Int)+1) * 85927258467824773875284049920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12646583180320607570300535570431 rfl
  have hBridge81 : (rdn ((q11EdgeS000G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P03AtanValue.lo))) = N3.frac (-757515559288) 1099511627776 := root129_rdn_cert (-757515559288 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687418067742598191002272399360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-757515559282 : Int)-1) * 687418067742598191002272399360000 < (-473601068776595248762233943503861 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 265879082958942509054902208036863 rfl
  have hInt84 : (-473601068776595248762233943503861 : Int) * 1099511627776 ≤ (-757515559282 : Int) * 687418067742598191002272399360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 421538984783655681947370191323136 rfl
  have hBridge85 : (rup ((q11EdgeS000G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P03AtanValue.hi))) = N3.frac (-757515559282) 1099511627776 := root129_rup_cert (-757515559282 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G023082P03.g.lo = N3.frac (-94689444911) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-757515559288 : Int) * 137438953472 = (-94689444911 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P03AtanValue.lo))) = q11EdgeS000G023082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G023082P03.g.hi = N3.frac (-378757779641) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-757515559282 : Int) * 549755813888 = (-378757779641 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P03AtanValue.hi))) = q11EdgeS000G023082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G023082P03.l.lo = N3.frac (158660011531) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (158660011531 : Int) * 274877906944 = (158660011531 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P03LogValue.lo) = q11EdgeS000G023082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G023082P03.l.hi = N3.frac (1269280092253) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1269280092253 : Int) * 2199023255552 = (1269280092253 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P03LogValue.hi) = q11EdgeS000G023082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G023082P03.a.lo = N3.frac (850815500647) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (850815500647 : Int) * 549755813888 = (850815500647 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G023082P03AtanValue.lo = q11EdgeS000G023082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G023082P03.a.hi = N3.frac (106351937581) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (106351937581 : Int) * 68719476736 = (106351937581 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS000G023082P03AtanValue.hi = q11EdgeS000G023082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G023082P03_exact : edge (q11EdgeS000G023082X - pinnedEdge 3) q11EdgeS000G023082Y = q11EdgeS000G023082P03 := by
  rw [q11EdgeS000G023082P03U_exact]
  exact q11EdgeS000G023082P03AtU_exact

end Li2Lean.P0.Q11Data
end
