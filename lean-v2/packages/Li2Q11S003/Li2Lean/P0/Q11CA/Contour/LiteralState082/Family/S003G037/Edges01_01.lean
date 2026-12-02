/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G037.Coordinates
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
def q11EdgeS003G037082P01U : Rat := ((5006454248198532320063 : Rat) / 2637177745242703122500)
def q11EdgeS003G037082P01LogArgument : Rat := ((26863018673873280070084444037357597472323969 : Rat) / 6954706460003387571656922330671250006250000)
def q11EdgeS003G037082P01AtanArgument : Rat := ((5006454248198532320063 : Rat) / 1341057245075000000000)
theorem q11EdgeS003G037082P01U_exact : q11EdgeS003G037082X - pinnedEdge 1 = q11EdgeS003G037082P01U := by
  have hBridge1 : q11EdgeS003G037082X = N3.frac (11990791805329091982001) (5274355490485406245000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2637177745242703122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11990791805329091982001 : Int) * 32 - (12 : Int) * 5274355490485406245000) * (2637177745242703122500 : Int) = (5006454248198532320063 : Int) * 5274355490485406245000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G037082X - pinnedEdge 1) = N3.frac (5006454248198532320063) (2637177745242703122500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G037082P01U = N3.frac (5006454248198532320063) (2637177745242703122500) := rfl
  have hInt9 : (2637177745242703122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2637177745242703122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5006454248198532320063 : Int) * 2637177745242703122500 = (5006454248198532320063 : Int) * 2637177745242703122500 := rfl
  have hBridge12 : (q11EdgeS003G037082X - pinnedEdge 1) = q11EdgeS003G037082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G037082P01LogArgument_exact : q11EdgeS003G037082P01U ^ 2 + q11EdgeS003G037082Y ^ 2 = q11EdgeS003G037082P01LogArgument := by
  have hBridge1 : q11EdgeS003G037082P01U = N3.frac (5006454248198532320063) (2637177745242703122500) := rfl
  have hInt2 : (2637177745242703122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2637177745242703122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6954706460003387571656922330671250006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5006454248198532320063 : Int) * (5006454248198532320063 : Int) * (6954706460003387571656922330671250006250000 : Int) = (25064584139305131458328819037357597472323969 : Int) * 2637177745242703122500 * 2637177745242703122500 := rfl
  have hBridge6 : (q11EdgeS003G037082P01U * q11EdgeS003G037082P01U) = N3.frac (25064584139305131458328819037357597472323969) (6954706460003387571656922330671250006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P01U ^ 2) = (q11EdgeS003G037082P01U * q11EdgeS003G037082P01U) := pow_two q11EdgeS003G037082P01U
  have hBridge8 : (q11EdgeS003G037082P01U ^ 2) = N3.frac (25064584139305131458328819037357597472323969) (6954706460003387571656922330671250006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082Y = N3.frac (536422898030000000) (1054871098097081249) := rfl
  have hInt10 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1112753033600542011465107572907400001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (536422898030000000 : Int) * (536422898030000000 : Int) * (1112753033600542011465107572907400001 : Int) = (287749525530903777880900000000000000 : Int) * 1054871098097081249 * 1054871098097081249 := rfl
  have hBridge14 : (q11EdgeS003G037082Y * q11EdgeS003G037082Y) = N3.frac (287749525530903777880900000000000000) (1112753033600542011465107572907400001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G037082Y ^ 2) = (q11EdgeS003G037082Y * q11EdgeS003G037082Y) := pow_two q11EdgeS003G037082Y
  have hBridge16 : (q11EdgeS003G037082Y ^ 2) = N3.frac (287749525530903777880900000000000000) (1112753033600542011465107572907400001) := hBridge15.trans hBridge14
  have hInt17 : (6954706460003387571656922330671250006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1112753033600542011465107572907400001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6954706460003387571656922330671250006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25064584139305131458328819037357597472323969 : Int) * 1112753033600542011465107572907400001 + (287749525530903777880900000000000000 : Int) * 6954706460003387571656922330671250006250000) * (6954706460003387571656922330671250006250000 : Int) = (26863018673873280070084444037357597472323969 : Int) * 6954706460003387571656922330671250006250000 * 1112753033600542011465107572907400001 := rfl
  have hBridge21 : ((q11EdgeS003G037082P01U ^ 2) + (q11EdgeS003G037082Y ^ 2)) = N3.frac (26863018673873280070084444037357597472323969) (6954706460003387571656922330671250006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G037082P01LogArgument = N3.frac (26863018673873280070084444037357597472323969) (6954706460003387571656922330671250006250000) := rfl
  have hInt23 : (6954706460003387571656922330671250006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6954706460003387571656922330671250006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26863018673873280070084444037357597472323969 : Int) * 6954706460003387571656922330671250006250000 = (26863018673873280070084444037357597472323969 : Int) * 6954706460003387571656922330671250006250000 := rfl
  have hBridge26 : ((q11EdgeS003G037082P01U ^ 2) + (q11EdgeS003G037082Y ^ 2)) = q11EdgeS003G037082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G037082P01AtanArgument_exact : q11EdgeS003G037082P01U / q11EdgeS003G037082Y = q11EdgeS003G037082P01AtanArgument := by
  have hBridge1 : q11EdgeS003G037082P01U = N3.frac (5006454248198532320063) (2637177745242703122500) := rfl
  have hBridge2 : q11EdgeS003G037082Y = N3.frac (536422898030000000) (1054871098097081249) := rfl
  have hInt3 : (2637177745242703122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1341057245075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (536422898030000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5006454248198532320063 : Int) * 1054871098097081249 * (1341057245075000000000 : Int) = (5006454248198532320063 : Int) * 2637177745242703122500 * (536422898030000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G037082P01U / q11EdgeS003G037082Y) = N3.frac (5006454248198532320063) (1341057245075000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G037082P01AtanArgument = N3.frac (5006454248198532320063) (1341057245075000000000) := rfl
  have hInt10 : (1341057245075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1341057245075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5006454248198532320063 : Int) * 1341057245075000000000 = (5006454248198532320063 : Int) * 1341057245075000000000 := rfl
  have hBridge13 : (q11EdgeS003G037082P01U / q11EdgeS003G037082Y) = q11EdgeS003G037082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G037082P01LogK : Int := 2
def q11EdgeS003G037082P01LogDown : Rat := ((530867146567 : Rat) / 549755813888)
def q11EdgeS003G037082P01LogUp : Rat := ((1061734293135 : Rat) / 1099511627776)
def q11EdgeS003G037082P01LogY : Rat := ((-18888667321 : Rat) / 1080622960455)
theorem q11EdgeS003G037082P01LogK_exact : logRed q11EdgeS003G037082P01LogArgument = q11EdgeS003G037082P01LogK := by
  have hBridge1 : q11EdgeS003G037082P01LogArgument = N3.frac (26863018673873280070084444037357597472323969) (6954706460003387571656922330671250006250000) := rfl
  have hInt2 : (6954706460003387571656922330671250006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2292332108993525739619671167107316349667871 : Int) * 26863018673873280070084444037357597472323969 + (8854286029863927081677434256127781268353226 : Int) * 6954706460003387571656922330671250006250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G037082P01LogArgument.num = (26863018673873280070084444037357597472323969 : Int) ∧ q11EdgeS003G037082P01LogArgument.den = (6954706460003387571656922330671250006250000 : Nat) := N3.canonical hInt2 (-2292332108993525739619671167107316349667871) (8854286029863927081677434256127781268353226) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 26863018673873280070084444037357597472323969 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (26863018673873280070084444037357597472323969 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 26863018673873280070084444037357597472323969 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6954706460003387571656922330671250006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6954706460003387571656922330671250006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6954706460003387571656922330671250006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6954706460003387571656922330671250006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26863018673873280070084444037357597472323969 : Int) * 1 * (27818825840013550286627689322685000025000000 : Int) = (26863018673873280070084444037357597472323969 : Int) * 6954706460003387571656922330671250006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G037082P01LogArgument / pow2z (2 : Int)) = N3.frac (26863018673873280070084444037357597472323969) (27818825840013550286627689322685000025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (27818825840013550286627689322685000025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27818825840013550286627689322685000024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (26863018673873280070084444037357597472323969 : Int) * 3 ≤ (4 : Int) * 27818825840013550286627689322685000025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30686247338434360936257425178667207683028093 rfl
  have hBridge42 : (q11EdgeS003G037082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (27818825840013550286627689322685000025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27818825840013550286627689322685000024999999 rfl
  have hInt45 : (2 : Int) * 27818825840013550286627689322685000025000000 ≤ (26863018673873280070084444037357597472323969 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24951404341592739636997953466702792366971907 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G037082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G037082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G037082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 26863018673873280070084444037357597472323969 : Int) - (Nat.log2 6954706460003387571656922330671250006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G037082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G037082P01LogDown_exact : rdn (q11EdgeS003G037082P01LogArgument / pow2z q11EdgeS003G037082P01LogK) = q11EdgeS003G037082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G037082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G037082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G037082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P01LogArgument = N3.frac (26863018673873280070084444037357597472323969) (6954706460003387571656922330671250006250000) := rfl
  have hInt10 : (6954706460003387571656922330671250006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26863018673873280070084444037357597472323969 : Int) * 1 * (27818825840013550286627689322685000025000000 : Int) = (26863018673873280070084444037357597472323969 : Int) * 6954706460003387571656922330671250006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P01LogArgument / pow2z q11EdgeS003G037082P01LogK) = N3.frac (26863018673873280070084444037357597472323969) (27818825840013550286627689322685000025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (27818825840013550286627689322685000025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1061734293134 : Int) * 27818825840013550286627689322685000025000000 ≤ (26863018673873280070084444037357597472323969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22854466056473609638311618107362936460962944 rfl
  have hInt18 : (26863018673873280070084444037357597472323969 : Int) * 1099511627776 < ((1061734293134 : Int)+1) * 27818825840013550286627689322685000025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4964359783539940648316071215322063564037055 rfl
  have hBridge19 : (rdn (q11EdgeS003G037082P01LogArgument / pow2z q11EdgeS003G037082P01LogK)) = N3.frac (1061734293134) 1099511627776 := root129_rdn_cert (1061734293134 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G037082P01LogDown = N3.frac (530867146567) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1061734293134 : Int) * 549755813888 = (530867146567 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G037082P01LogArgument / pow2z q11EdgeS003G037082P01LogK)) = q11EdgeS003G037082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G037082P01LogUp_exact : rup (q11EdgeS003G037082P01LogArgument / pow2z q11EdgeS003G037082P01LogK) = q11EdgeS003G037082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G037082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G037082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G037082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P01LogArgument = N3.frac (26863018673873280070084444037357597472323969) (6954706460003387571656922330671250006250000) := rfl
  have hInt10 : (6954706460003387571656922330671250006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26863018673873280070084444037357597472323969 : Int) * 1 * (27818825840013550286627689322685000025000000 : Int) = (26863018673873280070084444037357597472323969 : Int) * 6954706460003387571656922330671250006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P01LogArgument / pow2z q11EdgeS003G037082P01LogK) = N3.frac (26863018673873280070084444037357597472323969) (27818825840013550286627689322685000025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (27818825840013550286627689322685000025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1061734293135 : Int)-1) * 27818825840013550286627689322685000025000000 < (26863018673873280070084444037357597472323969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22854466056473609638311618107362936460962943 rfl
  have hInt18 : (26863018673873280070084444037357597472323969 : Int) * 1099511627776 ≤ (1061734293135 : Int) * 27818825840013550286627689322685000025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4964359783539940648316071215322063564037056 rfl
  have hBridge19 : (rup (q11EdgeS003G037082P01LogArgument / pow2z q11EdgeS003G037082P01LogK)) = N3.frac (1061734293135) 1099511627776 := root129_rup_cert (1061734293135 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G037082P01LogUp = N3.frac (1061734293135) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1061734293135 : Int) * 1099511627776 = (1061734293135 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G037082P01LogArgument / pow2z q11EdgeS003G037082P01LogK)) = q11EdgeS003G037082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G037082P01LogY_exact : logCoordinate q11EdgeS003G037082P01LogDown = q11EdgeS003G037082P01LogY := by
  have hBridge1 : q11EdgeS003G037082P01LogDown = N3.frac (530867146567) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((530867146567 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-18888667321 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G037082P01LogDown - (1 : Rat)) = N3.frac (-18888667321) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((530867146567 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1080622960455 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G037082P01LogDown + (1 : Rat)) = N3.frac (1080622960455) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1080622960455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1080622960455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-18888667321 : Int) * 549755813888 * (1080622960455 : Int) = (-18888667321 : Int) * 549755813888 * (1080622960455 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G037082P01LogDown - (1 : Rat)) / (q11EdgeS003G037082P01LogDown + (1 : Rat))) = N3.frac (-18888667321) (1080622960455) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G037082P01LogDown = ((q11EdgeS003G037082P01LogDown - (1 : Rat)) / (q11EdgeS003G037082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G037082P01LogDown = N3.frac (-18888667321) (1080622960455) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G037082P01LogY = N3.frac (-18888667321) (1080622960455) := rfl
  have hInt23 : (1080622960455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1080622960455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-18888667321 : Int) * 1080622960455 = (-18888667321 : Int) * 1080622960455 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G037082P01LogDown = q11EdgeS003G037082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G037082P01LogH0 : Rat := ((55738543467409386694090109088875560900640527086369859110072703889204017000394999740325223609394282059281619321500442624244 : Rat) / 55732866400633235597303107094220204644369259717369116826414729151078889670903419897859778816791473619565019328241787109375)
def q11EdgeS003G037082P01LogH1 : Rat := ((15911875329428308681126021967740589778922481298405695434194402002669776457682691403606879616101509 : Rat) / 47726874875269595294633518986265561974299504448945640868750958108178488068719429133021731655859375)
def q11EdgeS003G037082P01LogH2 : Rat := ((8175972133980892015331582318145500923504856541532139023072047051162603424 : Rat) / 40870939043138093717632253161836507758860615581337793167847031639120609375)
def q11EdgeS003G037082P01LogH3 : Rat := ((5001167625453127964137584796581829985642727608989 : Rat) / 34999854120628173639587716256734832536967109999375)
def q11EdgeS003G037082P01LogH4 : Rat := ((475867290558010524138172 : Rat) / 4281735269762604477292425)
def q11EdgeS003G037082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G037082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G037082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G037082P01LogP1 : Rat := ((356781753163413317041 : Rat) / 1167745982662528493807025)
def q11EdgeS003G037082P01LogP2 : Rat := ((127293219390358788461569417932342380995681 : Rat) / 1363630680024474297646274659353305163777939350625)
def q11EdgeS003G037082P01LogP3 : Rat := ((45415897979907207063681179498701846024840648802201032504699921 : Rat) / 1592374248433951703284373499811811990604959048623550383162871362563140625)
def q11EdgeS003G037082P01LogP4 : Rat := ((16203563702762014648806441730312673111044922437695885139655032776649587512940653761 : Rat) / 1859488631504010206284422817646710206790889783725154839042245121097863171508549187000846687890625)
def q11EdgeS003G037082P01LogP5 : Rat := ((5781135865366480620766330625410602085393248560225550890117224657193065732095762219829668776264102041201 : Rat) / 2171410379245450737557263912761826154975425703274121434795379057834242454710522853163368005849018452710325428373056640625)
def q11EdgeS003G037082P01LogP6 : Rat := ((2062603789321339531341768233247251831680509445065060804099788518763771837902267400287718148406446717984235207758954257406241 : Rat) / 2535655747075592538559860844611333458257589733318345546005090655231660349968451316365361952578689990090071974818733477546392755499689863525390625)
theorem q11EdgeS003G037082P01LogH6_exact : hsum (q11EdgeS003G037082P01LogY ^ 2) 6 0 = q11EdgeS003G037082P01LogH6 := by
  have hBridge1 : q11EdgeS003G037082P01LogY = N3.frac (-18888667321) (1080622960455) := rfl
  have hInt2 : (1080622960455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1080622960455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1167745982662528493807025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18888667321 : Int) * (-18888667321 : Int) * (1167745982662528493807025 : Int) = (356781753163413317041 : Int) * 1080622960455 * 1080622960455 := rfl
  have hBridge6 : (q11EdgeS003G037082P01LogY * q11EdgeS003G037082P01LogY) = N3.frac (356781753163413317041) (1167745982662528493807025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P01LogY ^ 2) = (q11EdgeS003G037082P01LogY * q11EdgeS003G037082P01LogY) := pow_two q11EdgeS003G037082P01LogY
  have hBridge8 : (q11EdgeS003G037082P01LogY ^ 2) = N3.frac (356781753163413317041) (1167745982662528493807025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G037082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G037082P01LogH5_exact : hsum (q11EdgeS003G037082P01LogY ^ 2) 5 1 = q11EdgeS003G037082P01LogH5 := by
  have hBridge1 : q11EdgeS003G037082P01LogY = N3.frac (-18888667321) (1080622960455) := rfl
  have hInt2 : (1080622960455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1080622960455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1167745982662528493807025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18888667321 : Int) * (-18888667321 : Int) * (1167745982662528493807025 : Int) = (356781753163413317041 : Int) * 1080622960455 * 1080622960455 := rfl
  have hBridge6 : (q11EdgeS003G037082P01LogY * q11EdgeS003G037082P01LogY) = N3.frac (356781753163413317041) (1167745982662528493807025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P01LogY ^ 2) = (q11EdgeS003G037082P01LogY * q11EdgeS003G037082P01LogY) := pow_two q11EdgeS003G037082P01LogY
  have hBridge8 : (q11EdgeS003G037082P01LogY ^ 2) = N3.frac (356781753163413317041) (1167745982662528493807025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1167745982662528493807025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (356781753163413317041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1167745982662528493807025 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G037082P01LogY ^ 2) * q11EdgeS003G037082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G037082P01LogY ^ 2) * q11EdgeS003G037082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G037082P01LogY ^ 2) * q11EdgeS003G037082P01LogH6)) = q11EdgeS003G037082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P01LogY ^ 2) 5 0 q11EdgeS003G037082P01LogH6 q11EdgeS003G037082P01LogH5 q11EdgeS003G037082P01LogH6_exact hBridge32
theorem q11EdgeS003G037082P01LogH4_exact : hsum (q11EdgeS003G037082P01LogY ^ 2) 4 2 = q11EdgeS003G037082P01LogH4 := by
  have hBridge1 : q11EdgeS003G037082P01LogY = N3.frac (-18888667321) (1080622960455) := rfl
  have hInt2 : (1080622960455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1080622960455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1167745982662528493807025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18888667321 : Int) * (-18888667321 : Int) * (1167745982662528493807025 : Int) = (356781753163413317041 : Int) * 1080622960455 * 1080622960455 := rfl
  have hBridge6 : (q11EdgeS003G037082P01LogY * q11EdgeS003G037082P01LogY) = N3.frac (356781753163413317041) (1167745982662528493807025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P01LogY ^ 2) = (q11EdgeS003G037082P01LogY * q11EdgeS003G037082P01LogY) := pow_two q11EdgeS003G037082P01LogY
  have hBridge8 : (q11EdgeS003G037082P01LogY ^ 2) = N3.frac (356781753163413317041) (1167745982662528493807025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P01LogH4 = N3.frac (475867290558010524138172) (4281735269762604477292425) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1167745982662528493807025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12845205809287813431877275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (356781753163413317041 : Int) * (1 : Int) * (12845205809287813431877275 : Int) = (356781753163413317041 : Int) * 1167745982662528493807025 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G037082P01LogY ^ 2) * q11EdgeS003G037082P01LogH5) = N3.frac (356781753163413317041) (12845205809287813431877275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12845205809287813431877275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4281735269762604477292425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12845205809287813431877275 + (356781753163413317041 : Int) * 9) * (4281735269762604477292425 : Int) = (475867290558010524138172 : Int) * 9 * 12845205809287813431877275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G037082P01LogY ^ 2) * q11EdgeS003G037082P01LogH5)) = N3.frac (475867290558010524138172) (4281735269762604477292425) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4281735269762604477292425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4281735269762604477292425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (475867290558010524138172 : Int) * 4281735269762604477292425 = (475867290558010524138172 : Int) * 4281735269762604477292425 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G037082P01LogY ^ 2) * q11EdgeS003G037082P01LogH5)) = q11EdgeS003G037082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P01LogY ^ 2) 4 1 q11EdgeS003G037082P01LogH5 q11EdgeS003G037082P01LogH4 q11EdgeS003G037082P01LogH5_exact hBridge32
theorem q11EdgeS003G037082P01LogH3_exact : hsum (q11EdgeS003G037082P01LogY ^ 2) 3 3 = q11EdgeS003G037082P01LogH3 := by
  have hBridge1 : q11EdgeS003G037082P01LogY = N3.frac (-18888667321) (1080622960455) := rfl
  have hInt2 : (1080622960455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1080622960455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1167745982662528493807025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18888667321 : Int) * (-18888667321 : Int) * (1167745982662528493807025 : Int) = (356781753163413317041 : Int) * 1080622960455 * 1080622960455 := rfl
  have hBridge6 : (q11EdgeS003G037082P01LogY * q11EdgeS003G037082P01LogY) = N3.frac (356781753163413317041) (1167745982662528493807025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P01LogY ^ 2) = (q11EdgeS003G037082P01LogY * q11EdgeS003G037082P01LogY) := pow_two q11EdgeS003G037082P01LogY
  have hBridge8 : (q11EdgeS003G037082P01LogY ^ 2) = N3.frac (356781753163413317041) (1167745982662528493807025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P01LogH3 = N3.frac (5001167625453127964137584796581829985642727608989) (34999854120628173639587716256734832536967109999375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P01LogH4 = N3.frac (475867290558010524138172) (4281735269762604477292425) := rfl
  have hInt19 : (1167745982662528493807025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4281735269762604477292425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4999979160089739091369673750962118933852444285625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (356781753163413317041 : Int) * (475867290558010524138172 : Int) * (4999979160089739091369673750962118933852444285625 : Int) = (169780766198410395415863659958721684326189052 : Int) * 1167745982662528493807025 * 4281735269762604477292425 := rfl
  have hBridge23 : ((q11EdgeS003G037082P01LogY ^ 2) * q11EdgeS003G037082P01LogH4) = N3.frac (169780766198410395415863659958721684326189052) (4999979160089739091369673750962118933852444285625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4999979160089739091369673750962118933852444285625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34999854120628173639587716256734832536967109999375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4999979160089739091369673750962118933852444285625 + (169780766198410395415863659958721684326189052 : Int) * 7) * (34999854120628173639587716256734832536967109999375 : Int) = (5001167625453127964137584796581829985642727608989 : Int) * 7 * 4999979160089739091369673750962118933852444285625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G037082P01LogY ^ 2) * q11EdgeS003G037082P01LogH4)) = N3.frac (5001167625453127964137584796581829985642727608989) (34999854120628173639587716256734832536967109999375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34999854120628173639587716256734832536967109999375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34999854120628173639587716256734832536967109999375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5001167625453127964137584796581829985642727608989 : Int) * 34999854120628173639587716256734832536967109999375 = (5001167625453127964137584796581829985642727608989 : Int) * 34999854120628173639587716256734832536967109999375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G037082P01LogY ^ 2) * q11EdgeS003G037082P01LogH4)) = q11EdgeS003G037082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P01LogY ^ 2) 3 2 q11EdgeS003G037082P01LogH4 q11EdgeS003G037082P01LogH3 q11EdgeS003G037082P01LogH4_exact hBridge32
theorem q11EdgeS003G037082P01LogH2_exact : hsum (q11EdgeS003G037082P01LogY ^ 2) 2 4 = q11EdgeS003G037082P01LogH2 := by
  have hBridge1 : q11EdgeS003G037082P01LogY = N3.frac (-18888667321) (1080622960455) := rfl
  have hInt2 : (1080622960455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1080622960455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1167745982662528493807025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18888667321 : Int) * (-18888667321 : Int) * (1167745982662528493807025 : Int) = (356781753163413317041 : Int) * 1080622960455 * 1080622960455 := rfl
  have hBridge6 : (q11EdgeS003G037082P01LogY * q11EdgeS003G037082P01LogY) = N3.frac (356781753163413317041) (1167745982662528493807025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P01LogY ^ 2) = (q11EdgeS003G037082P01LogY * q11EdgeS003G037082P01LogY) := pow_two q11EdgeS003G037082P01LogY
  have hBridge8 : (q11EdgeS003G037082P01LogY ^ 2) = N3.frac (356781753163413317041) (1167745982662528493807025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P01LogH2 = N3.frac (8175972133980892015331582318145500923504856541532139023072047051162603424) (40870939043138093717632253161836507758860615581337793167847031639120609375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P01LogH3 = N3.frac (5001167625453127964137584796581829985642727608989) (34999854120628173639587716256734832536967109999375) := rfl
  have hInt19 : (1167745982662528493807025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34999854120628173639587716256734832536967109999375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40870939043138093717632253161836507758860615581337793167847031639120609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (356781753163413317041 : Int) * (5001167625453127964137584796581829985642727608989 : Int) * (40870939043138093717632253161836507758860615581337793167847031639120609375 : Int) = (1784325353273271805131685778199371732733425264580389502640723338481549 : Int) * 1167745982662528493807025 * 34999854120628173639587716256734832536967109999375 := rfl
  have hBridge23 : ((q11EdgeS003G037082P01LogY ^ 2) * q11EdgeS003G037082P01LogH3) = N3.frac (1784325353273271805131685778199371732733425264580389502640723338481549) (40870939043138093717632253161836507758860615581337793167847031639120609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40870939043138093717632253161836507758860615581337793167847031639120609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40870939043138093717632253161836507758860615581337793167847031639120609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40870939043138093717632253161836507758860615581337793167847031639120609375 + (1784325353273271805131685778199371732733425264580389502640723338481549 : Int) * 5) * (40870939043138093717632253161836507758860615581337793167847031639120609375 : Int) = (8175972133980892015331582318145500923504856541532139023072047051162603424 : Int) * 5 * 40870939043138093717632253161836507758860615581337793167847031639120609375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G037082P01LogY ^ 2) * q11EdgeS003G037082P01LogH3)) = N3.frac (8175972133980892015331582318145500923504856541532139023072047051162603424) (40870939043138093717632253161836507758860615581337793167847031639120609375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40870939043138093717632253161836507758860615581337793167847031639120609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40870939043138093717632253161836507758860615581337793167847031639120609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8175972133980892015331582318145500923504856541532139023072047051162603424 : Int) * 40870939043138093717632253161836507758860615581337793167847031639120609375 = (8175972133980892015331582318145500923504856541532139023072047051162603424 : Int) * 40870939043138093717632253161836507758860615581337793167847031639120609375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G037082P01LogY ^ 2) * q11EdgeS003G037082P01LogH3)) = q11EdgeS003G037082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P01LogY ^ 2) 2 3 q11EdgeS003G037082P01LogH3 q11EdgeS003G037082P01LogH2 q11EdgeS003G037082P01LogH3_exact hBridge32
theorem q11EdgeS003G037082P01LogH1_exact : hsum (q11EdgeS003G037082P01LogY ^ 2) 1 5 = q11EdgeS003G037082P01LogH1 := by
  have hBridge1 : q11EdgeS003G037082P01LogY = N3.frac (-18888667321) (1080622960455) := rfl
  have hInt2 : (1080622960455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1080622960455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1167745982662528493807025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18888667321 : Int) * (-18888667321 : Int) * (1167745982662528493807025 : Int) = (356781753163413317041 : Int) * 1080622960455 * 1080622960455 := rfl
  have hBridge6 : (q11EdgeS003G037082P01LogY * q11EdgeS003G037082P01LogY) = N3.frac (356781753163413317041) (1167745982662528493807025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P01LogY ^ 2) = (q11EdgeS003G037082P01LogY * q11EdgeS003G037082P01LogY) := pow_two q11EdgeS003G037082P01LogY
  have hBridge8 : (q11EdgeS003G037082P01LogY ^ 2) = N3.frac (356781753163413317041) (1167745982662528493807025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P01LogH1 = N3.frac (15911875329428308681126021967740589778922481298405695434194402002669776457682691403606879616101509) (47726874875269595294633518986265561974299504448945640868750958108178488068719429133021731655859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P01LogH2 = N3.frac (8175972133980892015331582318145500923504856541532139023072047051162603424) (40870939043138093717632253161836507758860615581337793167847031639120609375) := rfl
  have hInt19 : (1167745982662528493807025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40870939043138093717632253161836507758860615581337793167847031639120609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47726874875269595294633518986265561974299504448945640868750958108178488068719429133021731655859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (356781753163413317041 : Int) * (8175972133980892015331582318145500923504856541532139023072047051162603424 : Int) * (47726874875269595294633518986265561974299504448945640868750958108178488068719429133021731655859375 : Int) = (2917037671776916248182305652069120822646482090481811277415966610280434776215025932969064148384 : Int) * 1167745982662528493807025 * 40870939043138093717632253161836507758860615581337793167847031639120609375 := rfl
  have hBridge23 : ((q11EdgeS003G037082P01LogY ^ 2) * q11EdgeS003G037082P01LogH2) = N3.frac (2917037671776916248182305652069120822646482090481811277415966610280434776215025932969064148384) (47726874875269595294633518986265561974299504448945640868750958108178488068719429133021731655859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47726874875269595294633518986265561974299504448945640868750958108178488068719429133021731655859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47726874875269595294633518986265561974299504448945640868750958108178488068719429133021731655859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47726874875269595294633518986265561974299504448945640868750958108178488068719429133021731655859375 + (2917037671776916248182305652069120822646482090481811277415966610280434776215025932969064148384 : Int) * 3) * (47726874875269595294633518986265561974299504448945640868750958108178488068719429133021731655859375 : Int) = (15911875329428308681126021967740589778922481298405695434194402002669776457682691403606879616101509 : Int) * 3 * 47726874875269595294633518986265561974299504448945640868750958108178488068719429133021731655859375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G037082P01LogY ^ 2) * q11EdgeS003G037082P01LogH2)) = N3.frac (15911875329428308681126021967740589778922481298405695434194402002669776457682691403606879616101509) (47726874875269595294633518986265561974299504448945640868750958108178488068719429133021731655859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47726874875269595294633518986265561974299504448945640868750958108178488068719429133021731655859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47726874875269595294633518986265561974299504448945640868750958108178488068719429133021731655859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15911875329428308681126021967740589778922481298405695434194402002669776457682691403606879616101509 : Int) * 47726874875269595294633518986265561974299504448945640868750958108178488068719429133021731655859375 = (15911875329428308681126021967740589778922481298405695434194402002669776457682691403606879616101509 : Int) * 47726874875269595294633518986265561974299504448945640868750958108178488068719429133021731655859375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G037082P01LogY ^ 2) * q11EdgeS003G037082P01LogH2)) = q11EdgeS003G037082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P01LogY ^ 2) 1 4 q11EdgeS003G037082P01LogH2 q11EdgeS003G037082P01LogH1 q11EdgeS003G037082P01LogH2_exact hBridge32
theorem q11EdgeS003G037082P01LogH0_exact : hsum (q11EdgeS003G037082P01LogY ^ 2) 0 6 = q11EdgeS003G037082P01LogH0 := by
  have hBridge1 : q11EdgeS003G037082P01LogY = N3.frac (-18888667321) (1080622960455) := rfl
  have hInt2 : (1080622960455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1080622960455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1167745982662528493807025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18888667321 : Int) * (-18888667321 : Int) * (1167745982662528493807025 : Int) = (356781753163413317041 : Int) * 1080622960455 * 1080622960455 := rfl
  have hBridge6 : (q11EdgeS003G037082P01LogY * q11EdgeS003G037082P01LogY) = N3.frac (356781753163413317041) (1167745982662528493807025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P01LogY ^ 2) = (q11EdgeS003G037082P01LogY * q11EdgeS003G037082P01LogY) := pow_two q11EdgeS003G037082P01LogY
  have hBridge8 : (q11EdgeS003G037082P01LogY ^ 2) = N3.frac (356781753163413317041) (1167745982662528493807025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P01LogH0 = N3.frac (55738543467409386694090109088875560900640527086369859110072703889204017000394999740325223609394282059281619321500442624244) (55732866400633235597303107094220204644369259717369116826414729151078889670903419897859778816791473619565019328241787109375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P01LogH1 = N3.frac (15911875329428308681126021967740589778922481298405695434194402002669776457682691403606879616101509) (47726874875269595294633518986265561974299504448945640868750958108178488068719429133021731655859375) := rfl
  have hInt19 : (1167745982662528493807025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47726874875269595294633518986265561974299504448945640868750958108178488068719429133021731655859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55732866400633235597303107094220204644369259717369116826414729151078889670903419897859778816791473619565019328241787109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (356781753163413317041 : Int) * (15911875329428308681126021967740589778922481298405695434194402002669776457682691403606879616101509 : Int) * (55732866400633235597303107094220204644369259717369116826414729151078889670903419897859778816791473619565019328241787109375 : Int) = (5677066776151096787001994655356256271267369000742283657974738125127329491579842465444792602808439716599993258655514869 : Int) * 1167745982662528493807025 * 47726874875269595294633518986265561974299504448945640868750958108178488068719429133021731655859375 := rfl
  have hBridge23 : ((q11EdgeS003G037082P01LogY ^ 2) * q11EdgeS003G037082P01LogH1) = N3.frac (5677066776151096787001994655356256271267369000742283657974738125127329491579842465444792602808439716599993258655514869) (55732866400633235597303107094220204644369259717369116826414729151078889670903419897859778816791473619565019328241787109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55732866400633235597303107094220204644369259717369116826414729151078889670903419897859778816791473619565019328241787109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (55732866400633235597303107094220204644369259717369116826414729151078889670903419897859778816791473619565019328241787109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55732866400633235597303107094220204644369259717369116826414729151078889670903419897859778816791473619565019328241787109375 + (5677066776151096787001994655356256271267369000742283657974738125127329491579842465444792602808439716599993258655514869 : Int) * 1) * (55732866400633235597303107094220204644369259717369116826414729151078889670903419897859778816791473619565019328241787109375 : Int) = (55738543467409386694090109088875560900640527086369859110072703889204017000394999740325223609394282059281619321500442624244 : Int) * 1 * 55732866400633235597303107094220204644369259717369116826414729151078889670903419897859778816791473619565019328241787109375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G037082P01LogY ^ 2) * q11EdgeS003G037082P01LogH1)) = N3.frac (55738543467409386694090109088875560900640527086369859110072703889204017000394999740325223609394282059281619321500442624244) (55732866400633235597303107094220204644369259717369116826414729151078889670903419897859778816791473619565019328241787109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55732866400633235597303107094220204644369259717369116826414729151078889670903419897859778816791473619565019328241787109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55732866400633235597303107094220204644369259717369116826414729151078889670903419897859778816791473619565019328241787109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55738543467409386694090109088875560900640527086369859110072703889204017000394999740325223609394282059281619321500442624244 : Int) * 55732866400633235597303107094220204644369259717369116826414729151078889670903419897859778816791473619565019328241787109375 = (55738543467409386694090109088875560900640527086369859110072703889204017000394999740325223609394282059281619321500442624244 : Int) * 55732866400633235597303107094220204644369259717369116826414729151078889670903419897859778816791473619565019328241787109375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G037082P01LogY ^ 2) * q11EdgeS003G037082P01LogH1)) = q11EdgeS003G037082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P01LogY ^ 2) 0 5 q11EdgeS003G037082P01LogH1 q11EdgeS003G037082P01LogH0 q11EdgeS003G037082P01LogH1_exact hBridge32
theorem q11EdgeS003G037082P01LogP0_exact : (q11EdgeS003G037082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G037082P01LogP0 := by
  have hBridge1 : q11EdgeS003G037082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G037082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G037082P01LogP1_exact : (q11EdgeS003G037082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G037082P01LogP1 := by
  have hBridge1 : q11EdgeS003G037082P01LogP1 = N3.frac (356781753163413317041) (1167745982662528493807025) := rfl
  have hBridge2 : q11EdgeS003G037082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G037082P01LogY = N3.frac (-18888667321) (1080622960455) := rfl
  have hInt4 : (1080622960455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1080622960455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1167745982662528493807025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18888667321 : Int) * (-18888667321 : Int) * (1167745982662528493807025 : Int) = (356781753163413317041 : Int) * 1080622960455 * 1080622960455 := rfl
  have hBridge8 : (q11EdgeS003G037082P01LogY * q11EdgeS003G037082P01LogY) = N3.frac (356781753163413317041) (1167745982662528493807025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P01LogY ^ 2) = (q11EdgeS003G037082P01LogY * q11EdgeS003G037082P01LogY) := pow_two q11EdgeS003G037082P01LogY
  have hBridge10 : (q11EdgeS003G037082P01LogY ^ 2) = N3.frac (356781753163413317041) (1167745982662528493807025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1167745982662528493807025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1167745982662528493807025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (356781753163413317041 : Int) * (1167745982662528493807025 : Int) = (356781753163413317041 : Int) * 1 * 1167745982662528493807025 := rfl
  have hBridge15 : (q11EdgeS003G037082P01LogP0 * (q11EdgeS003G037082P01LogY ^ 2)) = N3.frac (356781753163413317041) (1167745982662528493807025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1167745982662528493807025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1167745982662528493807025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (356781753163413317041 : Int) * 1167745982662528493807025 = (356781753163413317041 : Int) * 1167745982662528493807025 := rfl
  have hBridge19 : (q11EdgeS003G037082P01LogP0 * (q11EdgeS003G037082P01LogY ^ 2)) = q11EdgeS003G037082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P01LogY ^ 2) 0 q11EdgeS003G037082P01LogP0 q11EdgeS003G037082P01LogP1 q11EdgeS003G037082P01LogP0_exact hBridge19
theorem q11EdgeS003G037082P01LogP2_exact : (q11EdgeS003G037082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G037082P01LogP2 := by
  have hBridge1 : q11EdgeS003G037082P01LogP2 = N3.frac (127293219390358788461569417932342380995681) (1363630680024474297646274659353305163777939350625) := rfl
  have hBridge2 : q11EdgeS003G037082P01LogP1 = N3.frac (356781753163413317041) (1167745982662528493807025) := rfl
  have hBridge3 : q11EdgeS003G037082P01LogY = N3.frac (-18888667321) (1080622960455) := rfl
  have hInt4 : (1080622960455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1080622960455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1167745982662528493807025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18888667321 : Int) * (-18888667321 : Int) * (1167745982662528493807025 : Int) = (356781753163413317041 : Int) * 1080622960455 * 1080622960455 := rfl
  have hBridge8 : (q11EdgeS003G037082P01LogY * q11EdgeS003G037082P01LogY) = N3.frac (356781753163413317041) (1167745982662528493807025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P01LogY ^ 2) = (q11EdgeS003G037082P01LogY * q11EdgeS003G037082P01LogY) := pow_two q11EdgeS003G037082P01LogY
  have hBridge10 : (q11EdgeS003G037082P01LogY ^ 2) = N3.frac (356781753163413317041) (1167745982662528493807025) := hBridge9.trans hBridge8
  have hInt11 : (1167745982662528493807025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1167745982662528493807025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1363630680024474297646274659353305163777939350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (356781753163413317041 : Int) * (356781753163413317041 : Int) * (1363630680024474297646274659353305163777939350625 : Int) = (127293219390358788461569417932342380995681 : Int) * 1167745982662528493807025 * 1167745982662528493807025 := rfl
  have hBridge15 : (q11EdgeS003G037082P01LogP1 * (q11EdgeS003G037082P01LogY ^ 2)) = N3.frac (127293219390358788461569417932342380995681) (1363630680024474297646274659353305163777939350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1363630680024474297646274659353305163777939350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1363630680024474297646274659353305163777939350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (127293219390358788461569417932342380995681 : Int) * 1363630680024474297646274659353305163777939350625 = (127293219390358788461569417932342380995681 : Int) * 1363630680024474297646274659353305163777939350625 := rfl
  have hBridge19 : (q11EdgeS003G037082P01LogP1 * (q11EdgeS003G037082P01LogY ^ 2)) = q11EdgeS003G037082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P01LogY ^ 2) 1 q11EdgeS003G037082P01LogP1 q11EdgeS003G037082P01LogP2 q11EdgeS003G037082P01LogP1_exact hBridge19
theorem q11EdgeS003G037082P01LogP3_exact : (q11EdgeS003G037082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G037082P01LogP3 := by
  have hBridge1 : q11EdgeS003G037082P01LogP3 = N3.frac (45415897979907207063681179498701846024840648802201032504699921) (1592374248433951703284373499811811990604959048623550383162871362563140625) := rfl
  have hBridge2 : q11EdgeS003G037082P01LogP2 = N3.frac (127293219390358788461569417932342380995681) (1363630680024474297646274659353305163777939350625) := rfl
  have hBridge3 : q11EdgeS003G037082P01LogY = N3.frac (-18888667321) (1080622960455) := rfl
  have hInt4 : (1080622960455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1080622960455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1167745982662528493807025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18888667321 : Int) * (-18888667321 : Int) * (1167745982662528493807025 : Int) = (356781753163413317041 : Int) * 1080622960455 * 1080622960455 := rfl
  have hBridge8 : (q11EdgeS003G037082P01LogY * q11EdgeS003G037082P01LogY) = N3.frac (356781753163413317041) (1167745982662528493807025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P01LogY ^ 2) = (q11EdgeS003G037082P01LogY * q11EdgeS003G037082P01LogY) := pow_two q11EdgeS003G037082P01LogY
  have hBridge10 : (q11EdgeS003G037082P01LogY ^ 2) = N3.frac (356781753163413317041) (1167745982662528493807025) := hBridge9.trans hBridge8
  have hInt11 : (1363630680024474297646274659353305163777939350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1167745982662528493807025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1592374248433951703284373499811811990604959048623550383162871362563140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (127293219390358788461569417932342380995681 : Int) * (356781753163413317041 : Int) * (1592374248433951703284373499811811990604959048623550383162871362563140625 : Int) = (45415897979907207063681179498701846024840648802201032504699921 : Int) * 1363630680024474297646274659353305163777939350625 * 1167745982662528493807025 := rfl
  have hBridge15 : (q11EdgeS003G037082P01LogP2 * (q11EdgeS003G037082P01LogY ^ 2)) = N3.frac (45415897979907207063681179498701846024840648802201032504699921) (1592374248433951703284373499811811990604959048623550383162871362563140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1592374248433951703284373499811811990604959048623550383162871362563140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1592374248433951703284373499811811990604959048623550383162871362563140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45415897979907207063681179498701846024840648802201032504699921 : Int) * 1592374248433951703284373499811811990604959048623550383162871362563140625 = (45415897979907207063681179498701846024840648802201032504699921 : Int) * 1592374248433951703284373499811811990604959048623550383162871362563140625 := rfl
  have hBridge19 : (q11EdgeS003G037082P01LogP2 * (q11EdgeS003G037082P01LogY ^ 2)) = q11EdgeS003G037082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P01LogY ^ 2) 2 q11EdgeS003G037082P01LogP2 q11EdgeS003G037082P01LogP3 q11EdgeS003G037082P01LogP2_exact hBridge19
theorem q11EdgeS003G037082P01LogP4_exact : (q11EdgeS003G037082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G037082P01LogP4 := by
  have hBridge1 : q11EdgeS003G037082P01LogP4 = N3.frac (16203563702762014648806441730312673111044922437695885139655032776649587512940653761) (1859488631504010206284422817646710206790889783725154839042245121097863171508549187000846687890625) := rfl
  have hBridge2 : q11EdgeS003G037082P01LogP3 = N3.frac (45415897979907207063681179498701846024840648802201032504699921) (1592374248433951703284373499811811990604959048623550383162871362563140625) := rfl
  have hBridge3 : q11EdgeS003G037082P01LogY = N3.frac (-18888667321) (1080622960455) := rfl
  have hInt4 : (1080622960455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1080622960455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1167745982662528493807025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18888667321 : Int) * (-18888667321 : Int) * (1167745982662528493807025 : Int) = (356781753163413317041 : Int) * 1080622960455 * 1080622960455 := rfl
  have hBridge8 : (q11EdgeS003G037082P01LogY * q11EdgeS003G037082P01LogY) = N3.frac (356781753163413317041) (1167745982662528493807025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P01LogY ^ 2) = (q11EdgeS003G037082P01LogY * q11EdgeS003G037082P01LogY) := pow_two q11EdgeS003G037082P01LogY
  have hBridge10 : (q11EdgeS003G037082P01LogY ^ 2) = N3.frac (356781753163413317041) (1167745982662528493807025) := hBridge9.trans hBridge8
  have hInt11 : (1592374248433951703284373499811811990604959048623550383162871362563140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1167745982662528493807025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1859488631504010206284422817646710206790889783725154839042245121097863171508549187000846687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (45415897979907207063681179498701846024840648802201032504699921 : Int) * (356781753163413317041 : Int) * (1859488631504010206284422817646710206790889783725154839042245121097863171508549187000846687890625 : Int) = (16203563702762014648806441730312673111044922437695885139655032776649587512940653761 : Int) * 1592374248433951703284373499811811990604959048623550383162871362563140625 * 1167745982662528493807025 := rfl
  have hBridge15 : (q11EdgeS003G037082P01LogP3 * (q11EdgeS003G037082P01LogY ^ 2)) = N3.frac (16203563702762014648806441730312673111044922437695885139655032776649587512940653761) (1859488631504010206284422817646710206790889783725154839042245121097863171508549187000846687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1859488631504010206284422817646710206790889783725154839042245121097863171508549187000846687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1859488631504010206284422817646710206790889783725154839042245121097863171508549187000846687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16203563702762014648806441730312673111044922437695885139655032776649587512940653761 : Int) * 1859488631504010206284422817646710206790889783725154839042245121097863171508549187000846687890625 = (16203563702762014648806441730312673111044922437695885139655032776649587512940653761 : Int) * 1859488631504010206284422817646710206790889783725154839042245121097863171508549187000846687890625 := rfl
  have hBridge19 : (q11EdgeS003G037082P01LogP3 * (q11EdgeS003G037082P01LogY ^ 2)) = q11EdgeS003G037082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P01LogY ^ 2) 3 q11EdgeS003G037082P01LogP3 q11EdgeS003G037082P01LogP4 q11EdgeS003G037082P01LogP3_exact hBridge19
theorem q11EdgeS003G037082P01LogP5_exact : (q11EdgeS003G037082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G037082P01LogP5 := by
  have hBridge1 : q11EdgeS003G037082P01LogP5 = N3.frac (5781135865366480620766330625410602085393248560225550890117224657193065732095762219829668776264102041201) (2171410379245450737557263912761826154975425703274121434795379057834242454710522853163368005849018452710325428373056640625) := rfl
  have hBridge2 : q11EdgeS003G037082P01LogP4 = N3.frac (16203563702762014648806441730312673111044922437695885139655032776649587512940653761) (1859488631504010206284422817646710206790889783725154839042245121097863171508549187000846687890625) := rfl
  have hBridge3 : q11EdgeS003G037082P01LogY = N3.frac (-18888667321) (1080622960455) := rfl
  have hInt4 : (1080622960455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1080622960455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1167745982662528493807025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18888667321 : Int) * (-18888667321 : Int) * (1167745982662528493807025 : Int) = (356781753163413317041 : Int) * 1080622960455 * 1080622960455 := rfl
  have hBridge8 : (q11EdgeS003G037082P01LogY * q11EdgeS003G037082P01LogY) = N3.frac (356781753163413317041) (1167745982662528493807025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P01LogY ^ 2) = (q11EdgeS003G037082P01LogY * q11EdgeS003G037082P01LogY) := pow_two q11EdgeS003G037082P01LogY
  have hBridge10 : (q11EdgeS003G037082P01LogY ^ 2) = N3.frac (356781753163413317041) (1167745982662528493807025) := hBridge9.trans hBridge8
  have hInt11 : (1859488631504010206284422817646710206790889783725154839042245121097863171508549187000846687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1167745982662528493807025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2171410379245450737557263912761826154975425703274121434795379057834242454710522853163368005849018452710325428373056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16203563702762014648806441730312673111044922437695885139655032776649587512940653761 : Int) * (356781753163413317041 : Int) * (2171410379245450737557263912761826154975425703274121434795379057834242454710522853163368005849018452710325428373056640625 : Int) = (5781135865366480620766330625410602085393248560225550890117224657193065732095762219829668776264102041201 : Int) * 1859488631504010206284422817646710206790889783725154839042245121097863171508549187000846687890625 * 1167745982662528493807025 := rfl
  have hBridge15 : (q11EdgeS003G037082P01LogP4 * (q11EdgeS003G037082P01LogY ^ 2)) = N3.frac (5781135865366480620766330625410602085393248560225550890117224657193065732095762219829668776264102041201) (2171410379245450737557263912761826154975425703274121434795379057834242454710522853163368005849018452710325428373056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2171410379245450737557263912761826154975425703274121434795379057834242454710522853163368005849018452710325428373056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2171410379245450737557263912761826154975425703274121434795379057834242454710522853163368005849018452710325428373056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5781135865366480620766330625410602085393248560225550890117224657193065732095762219829668776264102041201 : Int) * 2171410379245450737557263912761826154975425703274121434795379057834242454710522853163368005849018452710325428373056640625 = (5781135865366480620766330625410602085393248560225550890117224657193065732095762219829668776264102041201 : Int) * 2171410379245450737557263912761826154975425703274121434795379057834242454710522853163368005849018452710325428373056640625 := rfl
  have hBridge19 : (q11EdgeS003G037082P01LogP4 * (q11EdgeS003G037082P01LogY ^ 2)) = q11EdgeS003G037082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P01LogY ^ 2) 4 q11EdgeS003G037082P01LogP4 q11EdgeS003G037082P01LogP5 q11EdgeS003G037082P01LogP4_exact hBridge19
theorem q11EdgeS003G037082P01LogP6_exact : (q11EdgeS003G037082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G037082P01LogP6 := by
  have hBridge1 : q11EdgeS003G037082P01LogP6 = N3.frac (2062603789321339531341768233247251831680509445065060804099788518763771837902267400287718148406446717984235207758954257406241) (2535655747075592538559860844611333458257589733318345546005090655231660349968451316365361952578689990090071974818733477546392755499689863525390625) := rfl
  have hBridge2 : q11EdgeS003G037082P01LogP5 = N3.frac (5781135865366480620766330625410602085393248560225550890117224657193065732095762219829668776264102041201) (2171410379245450737557263912761826154975425703274121434795379057834242454710522853163368005849018452710325428373056640625) := rfl
  have hBridge3 : q11EdgeS003G037082P01LogY = N3.frac (-18888667321) (1080622960455) := rfl
  have hInt4 : (1080622960455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1080622960455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1167745982662528493807025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18888667321 : Int) * (-18888667321 : Int) * (1167745982662528493807025 : Int) = (356781753163413317041 : Int) * 1080622960455 * 1080622960455 := rfl
  have hBridge8 : (q11EdgeS003G037082P01LogY * q11EdgeS003G037082P01LogY) = N3.frac (356781753163413317041) (1167745982662528493807025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P01LogY ^ 2) = (q11EdgeS003G037082P01LogY * q11EdgeS003G037082P01LogY) := pow_two q11EdgeS003G037082P01LogY
  have hBridge10 : (q11EdgeS003G037082P01LogY ^ 2) = N3.frac (356781753163413317041) (1167745982662528493807025) := hBridge9.trans hBridge8
  have hInt11 : (2171410379245450737557263912761826154975425703274121434795379057834242454710522853163368005849018452710325428373056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1167745982662528493807025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2535655747075592538559860844611333458257589733318345546005090655231660349968451316365361952578689990090071974818733477546392755499689863525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5781135865366480620766330625410602085393248560225550890117224657193065732095762219829668776264102041201 : Int) * (356781753163413317041 : Int) * (2535655747075592538559860844611333458257589733318345546005090655231660349968451316365361952578689990090071974818733477546392755499689863525390625 : Int) = (2062603789321339531341768233247251831680509445065060804099788518763771837902267400287718148406446717984235207758954257406241 : Int) * 2171410379245450737557263912761826154975425703274121434795379057834242454710522853163368005849018452710325428373056640625 * 1167745982662528493807025 := rfl
  have hBridge15 : (q11EdgeS003G037082P01LogP5 * (q11EdgeS003G037082P01LogY ^ 2)) = N3.frac (2062603789321339531341768233247251831680509445065060804099788518763771837902267400287718148406446717984235207758954257406241) (2535655747075592538559860844611333458257589733318345546005090655231660349968451316365361952578689990090071974818733477546392755499689863525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2535655747075592538559860844611333458257589733318345546005090655231660349968451316365361952578689990090071974818733477546392755499689863525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2535655747075592538559860844611333458257589733318345546005090655231660349968451316365361952578689990090071974818733477546392755499689863525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2062603789321339531341768233247251831680509445065060804099788518763771837902267400287718148406446717984235207758954257406241 : Int) * 2535655747075592538559860844611333458257589733318345546005090655231660349968451316365361952578689990090071974818733477546392755499689863525390625 = (2062603789321339531341768233247251831680509445065060804099788518763771837902267400287718148406446717984235207758954257406241 : Int) * 2535655747075592538559860844611333458257589733318345546005090655231660349968451316365361952578689990090071974818733477546392755499689863525390625 := rfl
  have hBridge19 : (q11EdgeS003G037082P01LogP5 * (q11EdgeS003G037082P01LogY ^ 2)) = q11EdgeS003G037082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P01LogY ^ 2) 5 q11EdgeS003G037082P01LogP5 q11EdgeS003G037082P01LogP6 q11EdgeS003G037082P01LogP5_exact hBridge19
def q11EdgeS003G037082P01LogPositive : QI := ⟨((371451298381 : Rat) / 274877906944), ((742902596763 : Rat) / 549755813888)⟩
theorem q11EdgeS003G037082P01LogPositive_exact : logPos q11EdgeS003G037082P01LogArgument q11EdgeS003G037082P01LogK = q11EdgeS003G037082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G037082P01LogArgument q11EdgeS003G037082P01LogK q11EdgeS003G037082P01LogDown q11EdgeS003G037082P01LogUp q11EdgeS003G037082P01LogY q11EdgeS003G037082P01LogH0 q11EdgeS003G037082P01LogP6 q11EdgeS003G037082P01LogPositive
    q11EdgeS003G037082P01LogDown_exact q11EdgeS003G037082P01LogUp_exact q11EdgeS003G037082P01LogY_exact q11EdgeS003G037082P01LogH0_exact q11EdgeS003G037082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P01LogDown = N3.frac (530867146567) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G037082P01LogUp = N3.frac (1061734293135) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G037082P01LogY = N3.frac (-18888667321) (1080622960455) := rfl
  have hBridge7 : q11EdgeS003G037082P01LogH0 = N3.frac (55738543467409386694090109088875560900640527086369859110072703889204017000394999740325223609394282059281619321500442624244) (55732866400633235597303107094220204644369259717369116826414729151078889670903419897859778816791473619565019328241787109375) := rfl
  have hBridge8 : q11EdgeS003G037082P01LogP6 = N3.frac (2062603789321339531341768233247251831680509445065060804099788518763771837902267400287718148406446717984235207758954257406241) (2535655747075592538559860844611333458257589733318345546005090655231660349968451316365361952578689990090071974818733477546392755499689863525390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (530867146567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 530867146566 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G037082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1080622960455 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1080622960454 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-18888667321 : Int) * 1 < (0 : Int) * 1080622960455 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18888667320 rfl
  have hBridge16 : q11EdgeS003G037082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G037082P01LogY) = N3.frac (18888667321) (1080622960455) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-18888667321) (1080622960455))
  have hInt18 : (1080622960455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (55732866400633235597303107094220204644369259717369116826414729151078889670903419897859778816791473619565019328241787109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (60226215084495287137823173802126150162474249881980191608949038958855858713425974284409187903472699287176385595843935376172669384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-18888667321 : Int) * (55738543467409386694090109088875560900640527086369859110072703889204017000394999740325223609394282059281619321500442624244 : Int) * (60226215084495287137823173802126150162474249881980191608949038958855858713425974284409187903472699287176385595843935376172669384765625 : Int) = (-1052826804512993710977312067376368891819474051944529702291804423886117520617289475686884537102783444137409307613987603283593125130324 : Int) * 1080622960455 * 55732866400633235597303107094220204644369259717369116826414729151078889670903419897859778816791473619565019328241787109375 := rfl
  have hBridge22 : (q11EdgeS003G037082P01LogY * q11EdgeS003G037082P01LogH0) = N3.frac (-1052826804512993710977312067376368891819474051944529702291804423886117520617289475686884537102783444137409307613987603283593125130324) (60226215084495287137823173802126150162474249881980191608949038958855858713425974284409187903472699287176385595843935376172669384765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (60226215084495287137823173802126150162474249881980191608949038958855858713425974284409187903472699287176385595843935376172669384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60226215084495287137823173802126150162474249881980191608949038958855858713425974284409187903472699287176385595843935376172669384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1052826804512993710977312067376368891819474051944529702291804423886117520617289475686884537102783444137409307613987603283593125130324 : Int) * (60226215084495287137823173802126150162474249881980191608949038958855858713425974284409187903472699287176385595843935376172669384765625 : Int) = (-2105653609025987421954624134752737783638948103889059404583608847772235041234578951373769074205566888274818615227975206567186250260648 : Int) * 1 * 60226215084495287137823173802126150162474249881980191608949038958855858713425974284409187903472699287176385595843935376172669384765625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G037082P01LogY * q11EdgeS003G037082P01LogH0)) = N3.frac (-2105653609025987421954624134752737783638948103889059404583608847772235041234578951373769074205566888274818615227975206567186250260648) (60226215084495287137823173802126150162474249881980191608949038958855858713425974284409187903472699287176385595843935376172669384765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1080622960455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2535655747075592538559860844611333458257589733318345546005090655231660349968451316365361952578689990090071974818733477546392755499689863525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2740087820099561517691865568136735895507509783591284514886684462357092541227949227342279223613203298436808189532647982499800209054239843157162540247802734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18888667321 : Int) * (2062603789321339531341768233247251831680509445065060804099788518763771837902267400287718148406446717984235207758954257406241 : Int) * (2740087820099561517691865568136735895507509783591284514886684462357092541227949227342279223613203298436808189532647982499800209054239843157162540247802734375 : Int) = (38959836791524754773600712909693271386121031267632258729277658217384252433284667435618247787463478347716526561974204927003086598150361 : Int) * 1080622960455 * 2535655747075592538559860844611333458257589733318345546005090655231660349968451316365361952578689990090071974818733477546392755499689863525390625 := rfl
  have hBridge32 : ((-q11EdgeS003G037082P01LogY) * q11EdgeS003G037082P01LogP6) = N3.frac (38959836791524754773600712909693271386121031267632258729277658217384252433284667435618247787463478347716526561974204927003086598150361) (2740087820099561517691865568136735895507509783591284514886684462357092541227949227342279223613203298436808189532647982499800209054239843157162540247802734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1080622960455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1080622960455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1167745982662528493807025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-18888667321 : Int) * (-18888667321 : Int) * (1167745982662528493807025 : Int) = (356781753163413317041 : Int) * 1080622960455 * 1080622960455 := rfl
  have hBridge37 : (q11EdgeS003G037082P01LogY * q11EdgeS003G037082P01LogY) = N3.frac (356781753163413317041) (1167745982662528493807025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G037082P01LogY ^ 2) = (q11EdgeS003G037082P01LogY * q11EdgeS003G037082P01LogY) := pow_two q11EdgeS003G037082P01LogY
  have hBridge39 : (q11EdgeS003G037082P01LogY ^ 2) = N3.frac (356781753163413317041) (1167745982662528493807025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1167745982662528493807025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1167745982662528493807025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1167745982662528493807025 - (356781753163413317041 : Int) * 1) * (1167745982662528493807025 : Int) = (1167389200909365080489984 : Int) * 1 * 1167745982662528493807025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G037082P01LogY ^ 2)) = N3.frac (1167389200909365080489984) (1167745982662528493807025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2740087820099561517691865568136735895507509783591284514886684462357092541227949227342279223613203298436808189532647982499800209054239843157162540247802734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1167745982662528493807025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2739250640309785814942058308805034479764189037474402822128354095558715359201626153962974737441961875469318676509793726986177155413303360123358412800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1167389200909365080489984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (38959836791524754773600712909693271386121031267632258729277658217384252433284667435618247787463478347716526561974204927003086598150361 : Int) * 1167745982662528493807025 * (2739250640309785814942058308805034479764189037474402822128354095558715359201626153962974737441961875469318676509793726986177155413303360123358412800000000000 : Int) = (38959836791524754773600712909693271386121031267632258729277658217384252433284667435618247787463478347716526561974204927003086598150361 : Int) * 2740087820099561517691865568136735895507509783591284514886684462357092541227949227342279223613203298436808189532647982499800209054239843157162540247802734375 * (1167389200909365080489984 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G037082P01LogY) * q11EdgeS003G037082P01LogP6) / ((1 : Rat) - (q11EdgeS003G037082P01LogY ^ 2))) = N3.frac (38959836791524754773600712909693271386121031267632258729277658217384252433284667435618247787463478347716526561974204927003086598150361) (2739250640309785814942058308805034479764189037474402822128354095558715359201626153962974737441961875469318676509793726986177155413303360123358412800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2739250640309785814942058308805034479764189037474402822128354095558715359201626153962974737441961875469318676509793726986177155413303360123358412800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1369625320154892907471029154402517239882094518737201411064177047779357679600813076981487368720980937734659338254896863493088577706651680061679206400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (38959836791524754773600712909693271386121031267632258729277658217384252433284667435618247787463478347716526561974204927003086598150361 : Int) * (1369625320154892907471029154402517239882094518737201411064177047779357679600813076981487368720980937734659338254896863493088577706651680061679206400000000000 : Int) = (38959836791524754773600712909693271386121031267632258729277658217384252433284667435618247787463478347716526561974204927003086598150361 : Int) * 1 * 2739250640309785814942058308805034479764189037474402822128354095558715359201626153962974737441961875469318676509793726986177155413303360123358412800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G037082P01LogY) * q11EdgeS003G037082P01LogP6) / ((1 : Rat) - (q11EdgeS003G037082P01LogY ^ 2)))) = N3.frac (38959836791524754773600712909693271386121031267632258729277658217384252433284667435618247787463478347716526561974204927003086598150361) (1369625320154892907471029154402517239882094518737201411064177047779357679600813076981487368720980937734659338254896863493088577706651680061679206400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G037082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G037082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G037082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G037082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1061734293135 : Int) * 549755813888 - (530867146567 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G037082P01LogUp - q11EdgeS003G037082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1061734293134 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (530867146567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1061734293134 : Int) = (1 : Int) * 1099511627776 * (530867146567 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G037082P01LogUp - q11EdgeS003G037082P01LogDown) / q11EdgeS003G037082P01LogDown) = N3.frac (1) (1061734293134) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (60226215084495287137823173802126150162474249881980191608949038958855858713425974284409187903472699287176385595843935376172669384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1369625320154892907471029154402517239882094518737201411064177047779357679600813076981487368720980937734659338254896863493088577706651680061679206400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (21092229930385350775053848977798765494184255588552901730388326535802108265852521385514905478303106441113753809125411697793564096682435872949859778560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2105653609025987421954624134752737783638948103889059404583608847772235041234578951373769074205566888274818615227975206567186250260648 : Int) * 1369625320154892907471029154402517239882094518737201411064177047779357679600813076981487368720980937734659338254896863493088577706651680061679206400000000000 - (38959836791524754773600712909693271386121031267632258729277658217384252433284667435618247787463478347716526561974204927003086598150361 : Int) * 60226215084495287137823173802126150162474249881980191608949038958855858713425974284409187903472699287176385595843935376172669384765625) * (21092229930385350775053848977798765494184255588552901730388326535802108265852521385514905478303106441113753809125411697793564096682435872949859778560000000000 : Int) = (-737435185209830429815084018580421695027637483795141121636387652948617723835651917566241772041928060546316326785831669232863210288442716853692960639477520449 : Int) * 60226215084495287137823173802126150162474249881980191608949038958855858713425974284409187903472699287176385595843935376172669384765625 * 1369625320154892907471029154402517239882094518737201411064177047779357679600813076981487368720980937734659338254896863493088577706651680061679206400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G037082P01LogY * q11EdgeS003G037082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082P01LogY) * q11EdgeS003G037082P01LogP6) / ((1 : Rat) - (q11EdgeS003G037082P01LogY ^ 2))))) = N3.frac (-737435185209830429815084018580421695027637483795141121636387652948617723835651917566241772041928060546316326785831669232863210288442716853692960639477520449) (21092229930385350775053848977798765494184255588552901730388326535802108265852521385514905478303106441113753809125411697793564096682435872949859778560000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G037082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (21092229930385350775053848977798765494184255588552901730388326535802108265852521385514905478303106441113753809125411697793564096682435872949859778560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1029894039569597205813176219619080346395715604909809654804117506630962317668580145777094994057768869195007510211201743056326371908322064108879872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-737435185209830429815084018580421695027637483795141121636387652948617723835651917566241772041928060546316326785831669232863210288442716853692960639477520449 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 21092229930385350775053848977798765494184255588552901730388326535802108265852521385514905478303106441113753809125411697793564096682435872949859778560000000000) * (1029894039569597205813176219619080346395715604909809654804117506630962317668580145777094994057768869195007510211201743056326371908322064108879872000000000000000000000 : Int) = (1391728722203494355741795055429540458298010090616087838277310646428865013112019802410151569993470573685411881337729308280593806826072750658911695766867132305472881123 : Int) * 21092229930385350775053848977798765494184255588552901730388326535802108265852521385514905478303106441113753809125411697793564096682435872949859778560000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G037082P01LogY * q11EdgeS003G037082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082P01LogY) * q11EdgeS003G037082P01LogP6) / ((1 : Rat) - (q11EdgeS003G037082P01LogY ^ 2))))) + ((q11EdgeS003G037082P01LogK : Rat) * L2.lo)) = N3.frac (1391728722203494355741795055429540458298010090616087838277310646428865013112019802410151569993470573685411881337729308280593806826072750658911695766867132305472881123) (1029894039569597205813176219619080346395715604909809654804117506630962317668580145777094994057768869195007510211201743056326371908322064108879872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (60226215084495287137823173802126150162474249881980191608949038958855858713425974284409187903472699287176385595843935376172669384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1369625320154892907471029154402517239882094518737201411064177047779357679600813076981487368720980937734659338254896863493088577706651680061679206400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (105461149651926753875269244888993827470921277942764508651941632679010541329262606927574527391515532205568769045627058488967820483412179364749298892800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2105653609025987421954624134752737783638948103889059404583608847772235041234578951373769074205566888274818615227975206567186250260648 : Int) * 1369625320154892907471029154402517239882094518737201411064177047779357679600813076981487368720980937734659338254896863493088577706651680061679206400000000000 + (38959836791524754773600712909693271386121031267632258729277658217384252433284667435618247787463478347716526561974204927003086598150361 : Int) * 60226215084495287137823173802126150162474249881980191608949038958855858713425974284409187903472699287176385595843935376172669384765625) * (105461149651926753875269244888993827470921277942764508651941632679010541329262606927574527391515532205568769045627058488967820483412179364749298892800000000000 : Int) = (-3687175926049152149069420278036213662903052909187612844388475625927873251333950828465731685334914463946496423769888970498767706351669556709706327861272446651 : Int) * 60226215084495287137823173802126150162474249881980191608949038958855858713425974284409187903472699287176385595843935376172669384765625 * 1369625320154892907471029154402517239882094518737201411064177047779357679600813076981487368720980937734659338254896863493088577706651680061679206400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G037082P01LogY * q11EdgeS003G037082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082P01LogY) * q11EdgeS003G037082P01LogP6) / ((1 : Rat) - (q11EdgeS003G037082P01LogY ^ 2))))) = N3.frac (-3687175926049152149069420278036213662903052909187612844388475625927873251333950828465731685334914463946496423769888970498767706351669556709706327861272446651) (105461149651926753875269244888993827470921277942764508651941632679010541329262606927574527391515532205568769045627058488967820483412179364749298892800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (105461149651926753875269244888993827470921277942764508651941632679010541329262606927574527391515532205568769045627058488967820483412179364749298892800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1061734293134 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (105461149651926753875269244888993827470921277942764508651941632679010541329262606927574527391515532205568769045627058488967820483412179364749298892800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3687175926049152149069420278036213662903052909187612844388475625927873251333950828465731685334914463946496423769888970498767706351669556709706327861272446651 : Int) * 1061734293134 + (1 : Int) * 105461149651926753875269244888993827470921277942764508651941632679010541329262606927574527391515532205568769045627058488967820483412179364749298892800000000000) * (105461149651926753875269244888993827470921277942764508651941632679010541329262606927574527391515532205568769045627058488967820483412179364749298892800000000000 : Int) = (-3687175925949823013395908930225750952076407485745355440349344701378657349922527160208901786198220269491200149235259176584795798782799512809576228661272446651 : Int) * 105461149651926753875269244888993827470921277942764508651941632679010541329262606927574527391515532205568769045627058488967820483412179364749298892800000000000 * 1061734293134 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G037082P01LogY * q11EdgeS003G037082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082P01LogY) * q11EdgeS003G037082P01LogP6) / ((1 : Rat) - (q11EdgeS003G037082P01LogY ^ 2))))) + ((q11EdgeS003G037082P01LogUp - q11EdgeS003G037082P01LogDown) / q11EdgeS003G037082P01LogDown)) = N3.frac (-3687175925949823013395908930225750952076407485745355440349344701378657349922527160208901786198220269491200149235259176584795798782799512809576228661272446651) (105461149651926753875269244888993827470921277942764508651941632679010541329262606927574527391515532205568769045627058488967820483412179364749298892800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G037082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (105461149651926753875269244888993827470921277942764508651941632679010541329262606927574527391515532205568769045627058488967820483412179364749298892800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1029894039569597205813176219619080346395715604909809654804117506630962317668580145777094994057768869195007510211201743056326371908322064108879872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3687175925949823013395908930225750952076407485745355440349344701378657349922527160208901786198220269491200149235259176584795798782799512809576228661272446651 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 105461149651926753875269244888993827470921277942764508651941632679010541329262606927574527391515532205568769045627058488967820483412179364749298892800000000000) * (1029894039569597205813176219619080346395715604909809654804117506630962317668580145777094994057768869195007510211201743056326371908322064108879872000000000000000000000 : Int) = (1391728722204464366834475069706690956645786637715778637327842249155915406535453549411912587148450507739079171762308705096908824313872244686615057246388026000038297117 : Int) * 105461149651926753875269244888993827470921277942764508651941632679010541329262606927574527391515532205568769045627058488967820483412179364749298892800000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G037082P01LogY * q11EdgeS003G037082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082P01LogY) * q11EdgeS003G037082P01LogP6) / ((1 : Rat) - (q11EdgeS003G037082P01LogY ^ 2))))) + ((q11EdgeS003G037082P01LogUp - q11EdgeS003G037082P01LogDown) / q11EdgeS003G037082P01LogDown)) + ((q11EdgeS003G037082P01LogK : Rat) * L2.hi)) = N3.frac (1391728722204464366834475069706690956645786637715778637327842249155915406535453549411912587148450507739079171762308705096908824313872244686615057246388026000038297117) (1029894039569597205813176219619080346395715604909809654804117506630962317668580145777094994057768869195007510211201743056326371908322064108879872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1029894039569597205813176219619080346395715604909809654804117506630962317668580145777094994057768869195007510211201743056326371908322064108879872000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1485805193524 : Int) * 1029894039569597205813176219619080346395715604909809654804117506630962317668580145777094994057768869195007510211201743056326371908322064108879872000000000000000000000 ≤ (1391728722203494355741795055429540458298010090616087838277310646428865013112019802410151569993470573685411881337729308280593806826072750658911695766867132305472881123 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 657102546913542571279776539502940997481543035047420290762852305056188388490881697867923434452993190669296196847084049450488544964382349444220321103643196974272872448 rfl
  have hInt115 : (1391728722203494355741795055429540458298010090616087838277310646428865013112019802410151569993470573685411881337729308280593806826072750658911695766867132305472881123 : Int) * 1099511627776 < ((1485805193524 : Int)+1) * 1029894039569597205813176219619080346395715604909809654804117506630962317668580145777094994057768869195007510211201743056326371908322064108879872000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 372791492656054634533399680116139348914172569862389364041265201574773929177698447909171559604775678525711313364117693605837826943939714664659550896356803025727127551 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G037082P01LogY * q11EdgeS003G037082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082P01LogY) * q11EdgeS003G037082P01LogP6) / ((1 : Rat) - (q11EdgeS003G037082P01LogY ^ 2))))) + ((q11EdgeS003G037082P01LogK : Rat) * L2.lo))) = N3.frac (1485805193524) 1099511627776 := root129_rdn_cert (1485805193524 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1029894039569597205813176219619080346395715604909809654804117506630962317668580145777094994057768869195007510211201743056326371908322064108879872000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1485805193526 : Int)-1) * 1029894039569597205813176219619080346395715604909809654804117506630962317668580145777094994057768869195007510211201743056326371908322064108879872000000000000000000000 < (1391728722204464366834475069706690956645786637715778637327842249155915406535453549411912587148450507739079171762308705096908824313872244686615057246388026000038297117 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 693746982817324261639264761177250502983589640477728428508073498606070460019517062704276196360080958530919440294639258398490071765373704550293963817518301451797921791 rfl
  have hInt119 : (1391728722204464366834475069706690956645786637715778637327842249155915406535453549411912587148450507739079171762308705096908824313872244686615057246388026000038297117 : Int) * 1099511627776 ≤ (1485805193526 : Int) * 1029894039569597205813176219619080346395715604909809654804117506630962317668580145777094994057768869195007510211201743056326371908322064108879872000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 336147056752272944173911458441829843412125964432081226296044008024891857649063083072818797697687910664088069916562484657836300142948359558585908182481698548202078208 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G037082P01LogY * q11EdgeS003G037082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082P01LogY) * q11EdgeS003G037082P01LogP6) / ((1 : Rat) - (q11EdgeS003G037082P01LogY ^ 2))))) + ((q11EdgeS003G037082P01LogUp - q11EdgeS003G037082P01LogDown) / q11EdgeS003G037082P01LogDown)) + ((q11EdgeS003G037082P01LogK : Rat) * L2.hi))) = N3.frac (1485805193526) 1099511627776 := root129_rup_cert (1485805193526 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G037082P01LogPositive.lo = N3.frac (371451298381) (274877906944) := rfl
  have hBridge122 : q11EdgeS003G037082P01LogPositive.hi = N3.frac (742902596763) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1485805193524 : Int) * 274877906944 = (371451298381 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G037082P01LogY * q11EdgeS003G037082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082P01LogY) * q11EdgeS003G037082P01LogP6) / ((1 : Rat) - (q11EdgeS003G037082P01LogY ^ 2))))) + ((q11EdgeS003G037082P01LogK : Rat) * L2.lo))) = q11EdgeS003G037082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1485805193526 : Int) * 549755813888 = (742902596763 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G037082P01LogY * q11EdgeS003G037082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082P01LogY) * q11EdgeS003G037082P01LogP6) / ((1 : Rat) - (q11EdgeS003G037082P01LogY ^ 2))))) + ((q11EdgeS003G037082P01LogUp - q11EdgeS003G037082P01LogDown) / q11EdgeS003G037082P01LogDown)) + ((q11EdgeS003G037082P01LogK : Rat) * L2.hi))) = q11EdgeS003G037082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G037082P01LogValue : QI := ⟨((371451298381 : Rat) / 274877906944), ((742902596763 : Rat) / 549755813888)⟩
theorem q11EdgeS003G037082P01LogValue_exact : logI q11EdgeS003G037082P01LogArgument = q11EdgeS003G037082P01LogValue := by
  refine q11LogI082_exact q11EdgeS003G037082P01LogArgument q11EdgeS003G037082P01LogK q11EdgeS003G037082P01LogPositive q11EdgeS003G037082P01LogValue q11EdgeS003G037082P01LogK_exact q11EdgeS003G037082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P01LogArgument = N3.frac (26863018673873280070084444037357597472323969) (6954706460003387571656922330671250006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6954706460003387571656922330671250006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6954706460003387571656922330671250006249999 rfl
  have hInt7 : (0 : Int) * 6954706460003387571656922330671250006250000 < (26863018673873280070084444037357597472323969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26863018673873280070084444037357597472323968 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G037082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G037082P01LogPositive.lo = N3.frac (371451298381) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G037082P01LogPositive.hi = N3.frac (742902596763) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G037082P01LogValue.lo = N3.frac (371451298381) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G037082P01LogValue.hi = N3.frac (742902596763) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (371451298381 : Int) * 274877906944 = (371451298381 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G037082P01LogPositive.lo = q11EdgeS003G037082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (742902596763 : Int) * 549755813888 = (742902596763 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G037082P01LogPositive.hi = q11EdgeS003G037082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G037082P01AtanMagnitude : Rat := ((5006454248198532320063 : Rat) / 1341057245075000000000)
def q11EdgeS003G037082P01AtanReduced : Rat := ((1341057245075000000000 : Rat) / 5006454248198532320063)
def q11EdgeS003G037082P01AtanRatio : Rat := ((357774732101467679937 : Rat) / 21366874237869129280252)
def q11EdgeS003G037082P01AtanDown : Rat := ((18410623551 : Rat) / 1099511627776)
def q11EdgeS003G037082P01AtanUp : Rat := ((287665993 : Rat) / 17179869184)
def q11EdgeS003G037082P01AtanIndex : Nat := 1
theorem q11EdgeS003G037082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G037082P01AtanArgument = q11EdgeS003G037082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G037082P01AtanArgument = N3.frac (5006454248198532320063) (1341057245075000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1341057245075000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1341057245074999999999 rfl
  have hInt5 : (0 : Int) * 1341057245075000000000 ≤ (5006454248198532320063 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5006454248198532320063 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G037082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G037082P01AtanMagnitude = N3.frac (5006454248198532320063) (1341057245075000000000) := rfl
  have hInt8 : (1341057245075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1341057245075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5006454248198532320063 : Int) * 1341057245075000000000 = (5006454248198532320063 : Int) * 1341057245075000000000 := rfl
  have hBridge11 : q11EdgeS003G037082P01AtanArgument = q11EdgeS003G037082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G037082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G037082P01AtanMagnitude = q11EdgeS003G037082P01AtanReduced := by
  have hBridge1 : q11EdgeS003G037082P01AtanMagnitude = N3.frac (5006454248198532320063) (1341057245075000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1341057245075000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1341057245074999999999 rfl
  have hInt5 : (1 : Int) * 1341057245075000000000 < (5006454248198532320063 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3665397003123532320062 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G037082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1341057245075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5006454248198532320063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5006454248198532320063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1341057245075000000000 * (5006454248198532320063 : Int) = (1341057245075000000000 : Int) * 1 * (5006454248198532320063 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G037082P01AtanMagnitude) = N3.frac (1341057245075000000000) (5006454248198532320063) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G037082P01AtanReduced = N3.frac (1341057245075000000000) (5006454248198532320063) := rfl
  have hInt14 : (5006454248198532320063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5006454248198532320063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1341057245075000000000 : Int) * 5006454248198532320063 = (1341057245075000000000 : Int) * 5006454248198532320063 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G037082P01AtanMagnitude) = q11EdgeS003G037082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G037082P01AtanIndex_exact : atIdx q11EdgeS003G037082P01AtanReduced = q11EdgeS003G037082P01AtanIndex := by
  have hBridge1 : q11EdgeS003G037082P01AtanReduced = N3.frac (1341057245075000000000) (5006454248198532320063) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5006454248198532320063 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5006454248198532320062 rfl
  have hInt12 : (1 : Int) * 5006454248198532320063 ≤ (1341057245075000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5722003712401467679937 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G037082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5006454248198532320063 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5006454248198532320062 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1341057245075000000000 : Int) * 8 < (3 : Int) * 5006454248198532320063 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4290904783995596960188 rfl
  have hBridge25 : q11EdgeS003G037082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G037082P01AtanIndex]
theorem q11EdgeS003G037082P01AtanRatio_exact : (q11EdgeS003G037082P01AtanReduced - (q11EdgeS003G037082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G037082P01AtanReduced * ((q11EdgeS003G037082P01AtanIndex : Rat) / 4)) = q11EdgeS003G037082P01AtanRatio := by
  have hBridge1 : q11EdgeS003G037082P01AtanReduced = N3.frac (1341057245075000000000) (5006454248198532320063) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G037082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G037082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G037082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G037082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5006454248198532320063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20025816992794129280252 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1341057245075000000000 : Int) * 4 - (1 : Int) * 5006454248198532320063) * (20025816992794129280252 : Int) = (357774732101467679937 : Int) * 5006454248198532320063 * 4 := rfl
  have hBridge16 : (q11EdgeS003G037082P01AtanReduced - ((q11EdgeS003G037082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (357774732101467679937) (20025816992794129280252) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5006454248198532320063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5006454248198532320063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1341057245075000000000 : Int) * (1 : Int) * (5006454248198532320063 : Int) = (335264311268750000000 : Int) * 5006454248198532320063 * 4 := rfl
  have hBridge22 : (q11EdgeS003G037082P01AtanReduced * ((q11EdgeS003G037082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (335264311268750000000) (5006454248198532320063) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5006454248198532320063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5006454248198532320063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5006454248198532320063 + (335264311268750000000 : Int) * 1) * (5006454248198532320063 : Int) = (5341718559467282320063 : Int) * 1 * 5006454248198532320063 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G037082P01AtanReduced * ((q11EdgeS003G037082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5341718559467282320063) (5006454248198532320063) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (20025816992794129280252 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5006454248198532320063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21366874237869129280252 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5341718559467282320063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (357774732101467679937 : Int) * 5006454248198532320063 * (21366874237869129280252 : Int) = (357774732101467679937 : Int) * 20025816992794129280252 * (5341718559467282320063 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G037082P01AtanReduced - ((q11EdgeS003G037082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G037082P01AtanReduced * ((q11EdgeS003G037082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (357774732101467679937) (21366874237869129280252) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G037082P01AtanRatio = N3.frac (357774732101467679937) (21366874237869129280252) := rfl
  have hInt35 : (21366874237869129280252 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (21366874237869129280252 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (357774732101467679937 : Int) * 21366874237869129280252 = (357774732101467679937 : Int) * 21366874237869129280252 := rfl
  have hBridge38 : ((q11EdgeS003G037082P01AtanReduced - ((q11EdgeS003G037082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G037082P01AtanReduced * ((q11EdgeS003G037082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G037082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G037082P01AtanDown_exact : rdn q11EdgeS003G037082P01AtanRatio = q11EdgeS003G037082P01AtanDown := by
  have hBridge1 : q11EdgeS003G037082P01AtanRatio = N3.frac (357774732101467679937) (21366874237869129280252) := rfl
  have hInt2 : 0 < (21366874237869129280252 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (18410623551 : Int) * 21366874237869129280252 ≤ (357774732101467679937 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15038482383313896715260 rfl
  have hInt4 : (357774732101467679937 : Int) * 1099511627776 < ((18410623551 : Int)+1) * 21366874237869129280252 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6328391854555232564991 rfl
  have hBridge5 : (rdn q11EdgeS003G037082P01AtanRatio) = N3.frac (18410623551) 1099511627776 := root129_rdn_cert (18410623551 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G037082P01AtanDown = N3.frac (18410623551) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18410623551 : Int) * 1099511627776 = (18410623551 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G037082P01AtanRatio) = q11EdgeS003G037082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G037082P01AtanUp_exact : rup q11EdgeS003G037082P01AtanRatio = q11EdgeS003G037082P01AtanUp := by
  have hBridge1 : q11EdgeS003G037082P01AtanRatio = N3.frac (357774732101467679937) (21366874237869129280252) := rfl
  have hInt2 : 0 < (21366874237869129280252 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((18410623552 : Int)-1) * 21366874237869129280252 < (357774732101467679937 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15038482383313896715259 rfl
  have hInt4 : (357774732101467679937 : Int) * 1099511627776 ≤ (18410623552 : Int) * 21366874237869129280252 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6328391854555232564992 rfl
  have hBridge5 : (rup q11EdgeS003G037082P01AtanRatio) = N3.frac (18410623552) 1099511627776 := root129_rup_cert (18410623552 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G037082P01AtanUp = N3.frac (287665993) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18410623552 : Int) * 17179869184 = (287665993 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G037082P01AtanRatio) = q11EdgeS003G037082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G037082P01AtanH0 : Rat := ((994073305989980022349919687599763010124066655010562110113616825721336210670477061122883525995180788095284881447717515821917 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G037082P01AtanH1 : Rat := ((822216696476298802057717464123641343192912629173079207765571907249375906909232042873037401246785129 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G037082P01AtanH2 : Rat := ((136019984163947854855636236402370579752879382471269592073540631355262019677 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G037082P01AtanH3 : Rat := ((16073013033195301067985524607698005475043540836615 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G037082P01AtanH4 : Rat := ((13295133456225091199121527 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G037082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G037082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G037082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G037082P01AtanP1 : Rat := ((338951059536635849601 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G037082P01AtanP2 : Rat := ((114887820761008060327225389994987091859201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G037082P01AtanP3 : Rat := ((38941348574798791258339899297398538707984921014749559304028801 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G037082P01AtanP4 : Rat := ((13199211359213514685980091293353674376420228522636090677330873874808088886808358401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G037082P01AtanP5 : Rat := ((4473886675253420211739718849471124606009193060334881620948718574036364202745237900670026390788740848001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G037082P01AtanP6 : Rat := ((1516428628823983851134394273698508614190584933998638728009447197596171182660442617448296012098716815082504568531029837497601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G037082P01AtanH6_exact : hsum (-q11EdgeS003G037082P01AtanDown ^ 2) 6 0 = q11EdgeS003G037082P01AtanH6 := by
  have hBridge1 : q11EdgeS003G037082P01AtanDown = N3.frac (18410623551) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18410623551 : Int) * (18410623551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (338951059536635849601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082P01AtanDown * q11EdgeS003G037082P01AtanDown) = N3.frac (338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P01AtanDown ^ 2) = (q11EdgeS003G037082P01AtanDown * q11EdgeS003G037082P01AtanDown) := pow_two q11EdgeS003G037082P01AtanDown
  have hBridge8 : (q11EdgeS003G037082P01AtanDown ^ 2) = N3.frac (338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P01AtanDown ^ 2)) = N3.frac (-338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G037082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G037082P01AtanH5_exact : hsum (-q11EdgeS003G037082P01AtanDown ^ 2) 5 1 = q11EdgeS003G037082P01AtanH5 := by
  have hBridge1 : q11EdgeS003G037082P01AtanDown = N3.frac (18410623551) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18410623551 : Int) * (18410623551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (338951059536635849601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082P01AtanDown * q11EdgeS003G037082P01AtanDown) = N3.frac (338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P01AtanDown ^ 2) = (q11EdgeS003G037082P01AtanDown * q11EdgeS003G037082P01AtanDown) := pow_two q11EdgeS003G037082P01AtanDown
  have hBridge8 : (q11EdgeS003G037082P01AtanDown ^ 2) = N3.frac (338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P01AtanDown ^ 2)) = N3.frac (-338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-338951059536635849601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P01AtanDown ^ 2)) * q11EdgeS003G037082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G037082P01AtanDown ^ 2)) * q11EdgeS003G037082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G037082P01AtanDown ^ 2)) * q11EdgeS003G037082P01AtanH6)) = q11EdgeS003G037082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P01AtanDown ^ 2) 5 0 q11EdgeS003G037082P01AtanH6 q11EdgeS003G037082P01AtanH5 q11EdgeS003G037082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_779add965db884ac : q11EdgeS003G037082P01AtanH4 = N3.frac (13295133456225091199121527) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G037082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P01AtanH4_exact : hsum (-q11EdgeS003G037082P01AtanDown ^ 2) 4 2 = q11EdgeS003G037082P01AtanH4 := by
  have hBridge1 : q11EdgeS003G037082P01AtanDown = N3.frac (18410623551) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18410623551 : Int) * (18410623551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (338951059536635849601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082P01AtanDown * q11EdgeS003G037082P01AtanDown) = N3.frac (338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P01AtanDown ^ 2) = (q11EdgeS003G037082P01AtanDown * q11EdgeS003G037082P01AtanDown) := pow_two q11EdgeS003G037082P01AtanDown
  have hBridge8 : (q11EdgeS003G037082P01AtanDown ^ 2) = N3.frac (338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P01AtanDown ^ 2)) = N3.frac (-338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P01AtanH4 = N3.frac (13295133456225091199121527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_779add965db884ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-338951059536635849601 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-338951059536635849601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P01AtanDown ^ 2)) * q11EdgeS003G037082P01AtanH5) = N3.frac (-338951059536635849601) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-338951059536635849601 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295133456225091199121527 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G037082P01AtanDown ^ 2)) * q11EdgeS003G037082P01AtanH5)) = N3.frac (13295133456225091199121527) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295133456225091199121527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295133456225091199121527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G037082P01AtanDown ^ 2)) * q11EdgeS003G037082P01AtanH5)) = q11EdgeS003G037082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P01AtanDown ^ 2) 4 1 q11EdgeS003G037082P01AtanH5 q11EdgeS003G037082P01AtanH4 q11EdgeS003G037082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a327a5919ba9fe2a : q11EdgeS003G037082P01AtanH3 = N3.frac (16073013033195301067985524607698005475043540836615) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G037082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P01AtanH3_exact : hsum (-q11EdgeS003G037082P01AtanDown ^ 2) 3 3 = q11EdgeS003G037082P01AtanH3 := by
  have hBridge1 : q11EdgeS003G037082P01AtanDown = N3.frac (18410623551) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18410623551 : Int) * (18410623551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (338951059536635849601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082P01AtanDown * q11EdgeS003G037082P01AtanDown) = N3.frac (338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P01AtanDown ^ 2) = (q11EdgeS003G037082P01AtanDown * q11EdgeS003G037082P01AtanDown) := pow_two q11EdgeS003G037082P01AtanDown
  have hBridge8 : (q11EdgeS003G037082P01AtanDown ^ 2) = N3.frac (338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P01AtanDown ^ 2)) = N3.frac (-338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P01AtanH3 = N3.frac (16073013033195301067985524607698005475043540836615) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a327a5919ba9fe2a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P01AtanH4 = N3.frac (13295133456225091199121527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_779add965db884ac
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-338951059536635849601 : Int) * (13295133456225091199121527 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-500711063518718893572650311586820167388162303 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P01AtanDown ^ 2)) * q11EdgeS003G037082P01AtanH4) = N3.frac (-500711063518718893572650311586820167388162303) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-500711063518718893572650311586820167388162303 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16073013033195301067985524607698005475043540836615 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G037082P01AtanDown ^ 2)) * q11EdgeS003G037082P01AtanH4)) = N3.frac (16073013033195301067985524607698005475043540836615) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16073013033195301067985524607698005475043540836615 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16073013033195301067985524607698005475043540836615 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G037082P01AtanDown ^ 2)) * q11EdgeS003G037082P01AtanH4)) = q11EdgeS003G037082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P01AtanDown ^ 2) 3 2 q11EdgeS003G037082P01AtanH4 q11EdgeS003G037082P01AtanH3 q11EdgeS003G037082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_510ef80b5dec7426 : q11EdgeS003G037082P01AtanH2 = N3.frac (136019984163947854855636236402370579752879382471269592073540631355262019677) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G037082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P01AtanH2_exact : hsum (-q11EdgeS003G037082P01AtanDown ^ 2) 2 4 = q11EdgeS003G037082P01AtanH2 := by
  have hBridge1 : q11EdgeS003G037082P01AtanDown = N3.frac (18410623551) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18410623551 : Int) * (18410623551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (338951059536635849601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082P01AtanDown * q11EdgeS003G037082P01AtanDown) = N3.frac (338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P01AtanDown ^ 2) = (q11EdgeS003G037082P01AtanDown * q11EdgeS003G037082P01AtanDown) := pow_two q11EdgeS003G037082P01AtanDown
  have hBridge8 : (q11EdgeS003G037082P01AtanDown ^ 2) = N3.frac (338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P01AtanDown ^ 2)) = N3.frac (-338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P01AtanH2 = N3.frac (136019984163947854855636236402370579752879382471269592073540631355262019677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_510ef80b5dec7426
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P01AtanH3 = N3.frac (16073013033195301067985524607698005475043540836615) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a327a5919ba9fe2a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-338951059536635849601 : Int) * (16073013033195301067985524607698005475043540836615 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-5447964797547704455534230966829193167375517630613540364609228853940615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P01AtanDown ^ 2)) * q11EdgeS003G037082P01AtanH3) = N3.frac (-5447964797547704455534230966829193167375517630613540364609228853940615) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-5447964797547704455534230966829193167375517630613540364609228853940615 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136019984163947854855636236402370579752879382471269592073540631355262019677 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G037082P01AtanDown ^ 2)) * q11EdgeS003G037082P01AtanH3)) = N3.frac (136019984163947854855636236402370579752879382471269592073540631355262019677) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136019984163947854855636236402370579752879382471269592073540631355262019677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136019984163947854855636236402370579752879382471269592073540631355262019677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G037082P01AtanDown ^ 2)) * q11EdgeS003G037082P01AtanH3)) = q11EdgeS003G037082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P01AtanDown ^ 2) 2 3 q11EdgeS003G037082P01AtanH3 q11EdgeS003G037082P01AtanH2 q11EdgeS003G037082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1f223e20f9bfc84f : q11EdgeS003G037082P01AtanH1 = N3.frac (822216696476298802057717464123641343192912629173079207765571907249375906909232042873037401246785129) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G037082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P01AtanH1_exact : hsum (-q11EdgeS003G037082P01AtanDown ^ 2) 1 5 = q11EdgeS003G037082P01AtanH1 := by
  have hBridge1 : q11EdgeS003G037082P01AtanDown = N3.frac (18410623551) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18410623551 : Int) * (18410623551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (338951059536635849601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082P01AtanDown * q11EdgeS003G037082P01AtanDown) = N3.frac (338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P01AtanDown ^ 2) = (q11EdgeS003G037082P01AtanDown * q11EdgeS003G037082P01AtanDown) := pow_two q11EdgeS003G037082P01AtanDown
  have hBridge8 : (q11EdgeS003G037082P01AtanDown ^ 2) = N3.frac (338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P01AtanDown ^ 2)) = N3.frac (-338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P01AtanH1 = N3.frac (822216696476298802057717464123641343192912629173079207765571907249375906909232042873037401246785129) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1f223e20f9bfc84f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P01AtanH2 = N3.frac (136019984163947854855636236402370579752879382471269592073540631355262019677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_510ef80b5dec7426
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-338951059536635849601 : Int) * (136019984163947854855636236402370579752879382471269592073540631355262019677 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-46104117750526554788630917212073643042870644744036221346370587392895838771522961934334074598877 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P01AtanDown ^ 2)) * q11EdgeS003G037082P01AtanH2) = N3.frac (-46104117750526554788630917212073643042870644744036221346370587392895838771522961934334074598877) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-46104117750526554788630917212073643042870644744036221346370587392895838771522961934334074598877 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822216696476298802057717464123641343192912629173079207765571907249375906909232042873037401246785129 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G037082P01AtanDown ^ 2)) * q11EdgeS003G037082P01AtanH2)) = N3.frac (822216696476298802057717464123641343192912629173079207765571907249375906909232042873037401246785129) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822216696476298802057717464123641343192912629173079207765571907249375906909232042873037401246785129 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822216696476298802057717464123641343192912629173079207765571907249375906909232042873037401246785129 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G037082P01AtanDown ^ 2)) * q11EdgeS003G037082P01AtanH2)) = q11EdgeS003G037082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P01AtanDown ^ 2) 1 4 q11EdgeS003G037082P01AtanH2 q11EdgeS003G037082P01AtanH1 q11EdgeS003G037082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b41cab00037ae84c : q11EdgeS003G037082P01AtanH0 = N3.frac (994073305989980022349919687599763010124066655010562110113616825721336210670477061122883525995180788095284881447717515821917) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G037082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P01AtanH0_exact : hsum (-q11EdgeS003G037082P01AtanDown ^ 2) 0 6 = q11EdgeS003G037082P01AtanH0 := by
  have hBridge1 : q11EdgeS003G037082P01AtanDown = N3.frac (18410623551) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18410623551 : Int) * (18410623551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (338951059536635849601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082P01AtanDown * q11EdgeS003G037082P01AtanDown) = N3.frac (338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P01AtanDown ^ 2) = (q11EdgeS003G037082P01AtanDown * q11EdgeS003G037082P01AtanDown) := pow_two q11EdgeS003G037082P01AtanDown
  have hBridge8 : (q11EdgeS003G037082P01AtanDown ^ 2) = N3.frac (338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P01AtanDown ^ 2)) = N3.frac (-338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P01AtanH0 = N3.frac (994073305989980022349919687599763010124066655010562110113616825721336210670477061122883525995180788095284881447717515821917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b41cab00037ae84c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P01AtanH1 = N3.frac (822216696476298802057717464123641343192912629173079207765571907249375906909232042873037401246785129) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1f223e20f9bfc84f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-338951059536635849601 : Int) * (822216696476298802057717464123641343192912629173079207765571907249375906909232042873037401246785129 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-92897073479784667609193621396561492870075228688942326187026546813123806006798809529935017672277007537839761790269127843 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P01AtanDown ^ 2)) * q11EdgeS003G037082P01AtanH1) = N3.frac (-92897073479784667609193621396561492870075228688942326187026546813123806006798809529935017672277007537839761790269127843) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-92897073479784667609193621396561492870075228688942326187026546813123806006798809529935017672277007537839761790269127843 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994073305989980022349919687599763010124066655010562110113616825721336210670477061122883525995180788095284881447717515821917 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G037082P01AtanDown ^ 2)) * q11EdgeS003G037082P01AtanH1)) = N3.frac (994073305989980022349919687599763010124066655010562110113616825721336210670477061122883525995180788095284881447717515821917) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994073305989980022349919687599763010124066655010562110113616825721336210670477061122883525995180788095284881447717515821917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994073305989980022349919687599763010124066655010562110113616825721336210670477061122883525995180788095284881447717515821917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G037082P01AtanDown ^ 2)) * q11EdgeS003G037082P01AtanH1)) = q11EdgeS003G037082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P01AtanDown ^ 2) 0 5 q11EdgeS003G037082P01AtanH1 q11EdgeS003G037082P01AtanH0 q11EdgeS003G037082P01AtanH1_exact hBridge33
theorem q11EdgeS003G037082P01AtanP0_exact : (q11EdgeS003G037082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G037082P01AtanP0 := by
  have hBridge1 : q11EdgeS003G037082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G037082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_05599d35fe5e5acc : q11EdgeS003G037082P01AtanP1 = N3.frac (338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G037082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P01AtanP1_exact : (q11EdgeS003G037082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G037082P01AtanP1 := by
  have hBridge1 : q11EdgeS003G037082P01AtanP1 = N3.frac (338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_05599d35fe5e5acc
  have hBridge2 : q11EdgeS003G037082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G037082P01AtanDown = N3.frac (18410623551) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18410623551 : Int) * (18410623551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (338951059536635849601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G037082P01AtanDown * q11EdgeS003G037082P01AtanDown) = N3.frac (338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P01AtanDown ^ 2) = (q11EdgeS003G037082P01AtanDown * q11EdgeS003G037082P01AtanDown) := pow_two q11EdgeS003G037082P01AtanDown
  have hBridge10 : (q11EdgeS003G037082P01AtanDown ^ 2) = N3.frac (338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (338951059536635849601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (338951059536635849601 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P01AtanP0 * (q11EdgeS003G037082P01AtanDown ^ 2)) = N3.frac (338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (338951059536635849601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (338951059536635849601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P01AtanP0 * (q11EdgeS003G037082P01AtanDown ^ 2)) = q11EdgeS003G037082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P01AtanDown ^ 2) 0 q11EdgeS003G037082P01AtanP0 q11EdgeS003G037082P01AtanP1 q11EdgeS003G037082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_eecdca56625badda : q11EdgeS003G037082P01AtanP2 = N3.frac (114887820761008060327225389994987091859201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G037082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P01AtanP2_exact : (q11EdgeS003G037082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G037082P01AtanP2 := by
  have hBridge1 : q11EdgeS003G037082P01AtanP2 = N3.frac (114887820761008060327225389994987091859201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eecdca56625badda
  have hBridge2 : q11EdgeS003G037082P01AtanP1 = N3.frac (338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_05599d35fe5e5acc
  have hBridge3 : q11EdgeS003G037082P01AtanDown = N3.frac (18410623551) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18410623551 : Int) * (18410623551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (338951059536635849601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G037082P01AtanDown * q11EdgeS003G037082P01AtanDown) = N3.frac (338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P01AtanDown ^ 2) = (q11EdgeS003G037082P01AtanDown * q11EdgeS003G037082P01AtanDown) := pow_two q11EdgeS003G037082P01AtanDown
  have hBridge10 : (q11EdgeS003G037082P01AtanDown ^ 2) = N3.frac (338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (338951059536635849601 : Int) * (338951059536635849601 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (114887820761008060327225389994987091859201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P01AtanP1 * (q11EdgeS003G037082P01AtanDown ^ 2)) = N3.frac (114887820761008060327225389994987091859201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (114887820761008060327225389994987091859201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (114887820761008060327225389994987091859201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P01AtanP1 * (q11EdgeS003G037082P01AtanDown ^ 2)) = q11EdgeS003G037082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P01AtanDown ^ 2) 1 q11EdgeS003G037082P01AtanP1 q11EdgeS003G037082P01AtanP2 q11EdgeS003G037082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_36852556ea08d06e : q11EdgeS003G037082P01AtanP3 = N3.frac (38941348574798791258339899297398538707984921014749559304028801) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G037082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P01AtanP3_exact : (q11EdgeS003G037082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G037082P01AtanP3 := by
  have hBridge1 : q11EdgeS003G037082P01AtanP3 = N3.frac (38941348574798791258339899297398538707984921014749559304028801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_36852556ea08d06e
  have hBridge2 : q11EdgeS003G037082P01AtanP2 = N3.frac (114887820761008060327225389994987091859201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eecdca56625badda
  have hBridge3 : q11EdgeS003G037082P01AtanDown = N3.frac (18410623551) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18410623551 : Int) * (18410623551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (338951059536635849601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G037082P01AtanDown * q11EdgeS003G037082P01AtanDown) = N3.frac (338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P01AtanDown ^ 2) = (q11EdgeS003G037082P01AtanDown * q11EdgeS003G037082P01AtanDown) := pow_two q11EdgeS003G037082P01AtanDown
  have hBridge10 : (q11EdgeS003G037082P01AtanDown ^ 2) = N3.frac (338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (114887820761008060327225389994987091859201 : Int) * (338951059536635849601 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (38941348574798791258339899297398538707984921014749559304028801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P01AtanP2 * (q11EdgeS003G037082P01AtanDown ^ 2)) = N3.frac (38941348574798791258339899297398538707984921014749559304028801) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38941348574798791258339899297398538707984921014749559304028801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (38941348574798791258339899297398538707984921014749559304028801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P01AtanP2 * (q11EdgeS003G037082P01AtanDown ^ 2)) = q11EdgeS003G037082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P01AtanDown ^ 2) 2 q11EdgeS003G037082P01AtanP2 q11EdgeS003G037082P01AtanP3 q11EdgeS003G037082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d427c4c443a0d1ce : q11EdgeS003G037082P01AtanP4 = N3.frac (13199211359213514685980091293353674376420228522636090677330873874808088886808358401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G037082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P01AtanP4_exact : (q11EdgeS003G037082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G037082P01AtanP4 := by
  have hBridge1 : q11EdgeS003G037082P01AtanP4 = N3.frac (13199211359213514685980091293353674376420228522636090677330873874808088886808358401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d427c4c443a0d1ce
  have hBridge2 : q11EdgeS003G037082P01AtanP3 = N3.frac (38941348574798791258339899297398538707984921014749559304028801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_36852556ea08d06e
  have hBridge3 : q11EdgeS003G037082P01AtanDown = N3.frac (18410623551) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18410623551 : Int) * (18410623551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (338951059536635849601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G037082P01AtanDown * q11EdgeS003G037082P01AtanDown) = N3.frac (338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P01AtanDown ^ 2) = (q11EdgeS003G037082P01AtanDown * q11EdgeS003G037082P01AtanDown) := pow_two q11EdgeS003G037082P01AtanDown
  have hBridge10 : (q11EdgeS003G037082P01AtanDown ^ 2) = N3.frac (338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38941348574798791258339899297398538707984921014749559304028801 : Int) * (338951059536635849601 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (13199211359213514685980091293353674376420228522636090677330873874808088886808358401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P01AtanP3 * (q11EdgeS003G037082P01AtanDown ^ 2)) = N3.frac (13199211359213514685980091293353674376420228522636090677330873874808088886808358401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13199211359213514685980091293353674376420228522636090677330873874808088886808358401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (13199211359213514685980091293353674376420228522636090677330873874808088886808358401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P01AtanP3 * (q11EdgeS003G037082P01AtanDown ^ 2)) = q11EdgeS003G037082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P01AtanDown ^ 2) 3 q11EdgeS003G037082P01AtanP3 q11EdgeS003G037082P01AtanP4 q11EdgeS003G037082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6178464ef44fa93b : q11EdgeS003G037082P01AtanP5 = N3.frac (4473886675253420211739718849471124606009193060334881620948718574036364202745237900670026390788740848001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G037082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P01AtanP5_exact : (q11EdgeS003G037082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G037082P01AtanP5 := by
  have hBridge1 : q11EdgeS003G037082P01AtanP5 = N3.frac (4473886675253420211739718849471124606009193060334881620948718574036364202745237900670026390788740848001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6178464ef44fa93b
  have hBridge2 : q11EdgeS003G037082P01AtanP4 = N3.frac (13199211359213514685980091293353674376420228522636090677330873874808088886808358401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d427c4c443a0d1ce
  have hBridge3 : q11EdgeS003G037082P01AtanDown = N3.frac (18410623551) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18410623551 : Int) * (18410623551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (338951059536635849601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G037082P01AtanDown * q11EdgeS003G037082P01AtanDown) = N3.frac (338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P01AtanDown ^ 2) = (q11EdgeS003G037082P01AtanDown * q11EdgeS003G037082P01AtanDown) := pow_two q11EdgeS003G037082P01AtanDown
  have hBridge10 : (q11EdgeS003G037082P01AtanDown ^ 2) = N3.frac (338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13199211359213514685980091293353674376420228522636090677330873874808088886808358401 : Int) * (338951059536635849601 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4473886675253420211739718849471124606009193060334881620948718574036364202745237900670026390788740848001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P01AtanP4 * (q11EdgeS003G037082P01AtanDown ^ 2)) = N3.frac (4473886675253420211739718849471124606009193060334881620948718574036364202745237900670026390788740848001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4473886675253420211739718849471124606009193060334881620948718574036364202745237900670026390788740848001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4473886675253420211739718849471124606009193060334881620948718574036364202745237900670026390788740848001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P01AtanP4 * (q11EdgeS003G037082P01AtanDown ^ 2)) = q11EdgeS003G037082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P01AtanDown ^ 2) 4 q11EdgeS003G037082P01AtanP4 q11EdgeS003G037082P01AtanP5 q11EdgeS003G037082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f61616e28be072b9 : q11EdgeS003G037082P01AtanP6 = N3.frac (1516428628823983851134394273698508614190584933998638728009447197596171182660442617448296012098716815082504568531029837497601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G037082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P01AtanP6_exact : (q11EdgeS003G037082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G037082P01AtanP6 := by
  have hBridge1 : q11EdgeS003G037082P01AtanP6 = N3.frac (1516428628823983851134394273698508614190584933998638728009447197596171182660442617448296012098716815082504568531029837497601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f61616e28be072b9
  have hBridge2 : q11EdgeS003G037082P01AtanP5 = N3.frac (4473886675253420211739718849471124606009193060334881620948718574036364202745237900670026390788740848001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6178464ef44fa93b
  have hBridge3 : q11EdgeS003G037082P01AtanDown = N3.frac (18410623551) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18410623551 : Int) * (18410623551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (338951059536635849601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G037082P01AtanDown * q11EdgeS003G037082P01AtanDown) = N3.frac (338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P01AtanDown ^ 2) = (q11EdgeS003G037082P01AtanDown * q11EdgeS003G037082P01AtanDown) := pow_two q11EdgeS003G037082P01AtanDown
  have hBridge10 : (q11EdgeS003G037082P01AtanDown ^ 2) = N3.frac (338951059536635849601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4473886675253420211739718849471124606009193060334881620948718574036364202745237900670026390788740848001 : Int) * (338951059536635849601 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1516428628823983851134394273698508614190584933998638728009447197596171182660442617448296012098716815082504568531029837497601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P01AtanP5 * (q11EdgeS003G037082P01AtanDown ^ 2)) = N3.frac (1516428628823983851134394273698508614190584933998638728009447197596171182660442617448296012098716815082504568531029837497601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1516428628823983851134394273698508614190584933998638728009447197596171182660442617448296012098716815082504568531029837497601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1516428628823983851134394273698508614190584933998638728009447197596171182660442617448296012098716815082504568531029837497601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P01AtanP5 * (q11EdgeS003G037082P01AtanDown ^ 2)) = q11EdgeS003G037082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P01AtanDown ^ 2) 5 q11EdgeS003G037082P01AtanP5 q11EdgeS003G037082P01AtanP6 q11EdgeS003G037082P01AtanP5_exact hBridge19
def q11EdgeS003G037082P01AtanSeries : QI := ⟨((287627174564106484188733266727185968685023241882646898124353236932758493962576047617944733970445604083808722198009506471109634347662175473283874908569717789761 : Rat) / (5005 * 2 ^ 520)), ((287627174579730835683086305010653835675521009932025366271367232580765597206952263357921108264365181347761935328870016554256405501629338694537110894152683006911 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G037082P01AtanShifted : QI := ⟨((428786647842950758376844032726713653412323984879274486309289661990837658705552585782790122403186320563761463893788278104774158679236237542890825984452835163196232495881614961 : Rat) / (477313995361328125 * 2 ^ 520)), ((428786647844440812653187507169426586820487263606689651371187656921603225227997835850806176358915313579511073281412168994019014482962579259249872113252421175028654085885299087 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G037082P01AtanPositive : QI := ⟨((2144699238651169957343809007037839908393894160163524410616343712708687569681413458883483373385516614363453018496127063718228676123674320230428324773260350396469670328797591153 : Rat) / (477313995361328125 * 2 ^ 520)), ((2144699238652660011628344141476812936831765446107250642556663854359675905839540645600160002166748305452798011289796529760743625854429881024487937086566014604418046559093688719 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G037082P01AtanValue : QI := ⟨((719671517145 : Rat) / 549755813888), ((359835758573 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_61415f464ba4357a : q11EdgeS003G037082P01AtanSeries.lo = N3.frac (287627174564106484188733266727185968685023241882646898124353236932758493962576047617944733970445604083808722198009506471109634347662175473283874908569717789761) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G037082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bd50ebc00a60186a : q11EdgeS003G037082P01AtanSeries.hi = N3.frac (287627174579730835683086305010653835675521009932025366271367232580765597206952263357921108264365181347761935328870016554256405501629338694537110894152683006911) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G037082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P01AtanSeries_exact : atser q11EdgeS003G037082P01AtanRatio = q11EdgeS003G037082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G037082P01AtanRatio q11EdgeS003G037082P01AtanDown q11EdgeS003G037082P01AtanUp q11EdgeS003G037082P01AtanH0 q11EdgeS003G037082P01AtanP6 q11EdgeS003G037082P01AtanSeries
    q11EdgeS003G037082P01AtanDown_exact q11EdgeS003G037082P01AtanUp_exact q11EdgeS003G037082P01AtanH0_exact q11EdgeS003G037082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P01AtanDown = N3.frac (18410623551) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G037082P01AtanUp = N3.frac (287665993) (17179869184) := rfl
  have hBridge6 : q11EdgeS003G037082P01AtanH0 = N3.frac (994073305989980022349919687599763010124066655010562110113616825721336210670477061122883525995180788095284881447717515821917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b41cab00037ae84c
  have hBridge7 : q11EdgeS003G037082P01AtanP6 = N3.frac (1516428628823983851134394273698508614190584933998638728009447197596171182660442617448296012098716815082504568531029837497601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f61616e28be072b9
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (18410623551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18410623551 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G037082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (18410623551 : Int) * (994073305989980022349919687599763010124066655010562110113616825721336210670477061122883525995180788095284881447717515821917 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (18301509418679555569494937763482759536208792990631246938206009217415095003358982481914225948716796129809792270435591071986200242167267 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G037082P01AtanDown * q11EdgeS003G037082P01AtanH0) = N3.frac (18301509418679555569494937763482759536208792990631246938206009217415095003358982481914225948716796129809792270435591071986200242167267) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (18410623551 : Int) * (1516428628823983851134394273698508614190584933998638728009447197596171182660442617448296012098716815082504568531029837497601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (27918396627237474523338557281473302565993555788341118767831411926555019762915867688877682085164016732637670617462471400517035876601151 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G037082P01AtanDown * q11EdgeS003G037082P01AtanP6) = N3.frac (27918396627237474523338557281473302565993555788341118767831411926555019762915867688877682085164016732637670617462471400517035876601151) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (27918396627237474523338557281473302565993555788341118767831411926555019762915867688877682085164016732637670617462471400517035876601151 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (27918396627237474523338557281473302565993555788341118767831411926555019762915867688877682085164016732637670617462471400517035876601151 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G037082P01AtanDown * q11EdgeS003G037082P01AtanP6) / (13 : Rat)) = N3.frac (27918396627237474523338557281473302565993555788341118767831411926555019762915867688877682085164016732637670617462471400517035876601151) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((18301509418679555569494937763482759536208792990631246938206009217415095003358982481914225948716796129809792270435591071986200242167267 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (27918396627237474523338557281473302565993555788341118767831411926555019762915867688877682085164016732637670617462471400517035876601151 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (287627174564106484188733266727185968685023241882646898124353236932758493962576047617944733970445604083808722198009506471109634347662175473283874908569717789761 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G037082P01AtanDown * q11EdgeS003G037082P01AtanH0) - ((q11EdgeS003G037082P01AtanDown * q11EdgeS003G037082P01AtanP6) / (13 : Rat))) = N3.frac (287627174564106484188733266727185968685023241882646898124353236932758493962576047617944733970445604083808722198009506471109634347662175473283874908569717789761) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((18301509418679555569494937763482759536208792990631246938206009217415095003358982481914225948716796129809792270435591071986200242167267 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (27918396627237474523338557281473302565993555788341118767831411926555019762915867688877682085164016732637670617462471400517035876601151 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (287627174564106484188754763892588941540406212571753632567329051970715516624027277805128181335663049301929158013215082763993765354037621576262273026194700676031 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G037082P01AtanDown * q11EdgeS003G037082P01AtanH0) + ((q11EdgeS003G037082P01AtanDown * q11EdgeS003G037082P01AtanP6) / (13 : Rat))) = N3.frac (287627174564106484188754763892588941540406212571753632567329051970715516624027277805128181335663049301929158013215082763993765354037621576262273026194700676031) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((287665993 : Int) * 1099511627776 - (18410623551 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G037082P01AtanUp - q11EdgeS003G037082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((287627174564106484188754763892588941540406212571753632567329051970715516624027277805128181335663049301929158013215082763993765354037621576262273026194700676031 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (287627174579730835683086305010653835675521009932025366271367232580765597206952263357921108264365181347761935328870016554256405501629338694537110894152683006911 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G037082P01AtanDown * q11EdgeS003G037082P01AtanH0) + ((q11EdgeS003G037082P01AtanDown * q11EdgeS003G037082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G037082P01AtanUp - q11EdgeS003G037082P01AtanDown)) = N3.frac (287627174579730835683086305010653835675521009932025366271367232580765597206952263357921108264365181347761935328870016554256405501629338694537110894152683006911) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G037082P01AtanSeries.lo = N3.frac (287627174564106484188733266727185968685023241882646898124353236932758493962576047617944733970445604083808722198009506471109634347662175473283874908569717789761) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61415f464ba4357a
  have hBridge52 : q11EdgeS003G037082P01AtanSeries.hi = N3.frac (287627174579730835683086305010653835675521009932025366271367232580765597206952263357921108264365181347761935328870016554256405501629338694537110894152683006911) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd50ebc00a60186a
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (287627174564106484188733266727185968685023241882646898124353236932758493962576047617944733970445604083808722198009506471109634347662175473283874908569717789761 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (287627174564106484188733266727185968685023241882646898124353236932758493962576047617944733970445604083808722198009506471109634347662175473283874908569717789761 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G037082P01AtanDown * q11EdgeS003G037082P01AtanH0) - ((q11EdgeS003G037082P01AtanDown * q11EdgeS003G037082P01AtanP6) / (13 : Rat))) = q11EdgeS003G037082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (287627174579730835683086305010653835675521009932025366271367232580765597206952263357921108264365181347761935328870016554256405501629338694537110894152683006911 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (287627174579730835683086305010653835675521009932025366271367232580765597206952263357921108264365181347761935328870016554256405501629338694537110894152683006911 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G037082P01AtanDown * q11EdgeS003G037082P01AtanH0) + ((q11EdgeS003G037082P01AtanDown * q11EdgeS003G037082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G037082P01AtanUp - q11EdgeS003G037082P01AtanDown)) = q11EdgeS003G037082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b362b5648b47e68a : q11EdgeS003G037082P01AtanShifted.lo = N3.frac (428786647842950758376844032726713653412323984879274486309289661990837658705552585782790122403186320563761463893788278104774158679236237542890825984452835163196232495881614961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G037082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b827b51425cf0b0b : q11EdgeS003G037082P01AtanShifted.hi = N3.frac (428786647844440812653187507169426586820487263606689651371187656921603225227997835850806176358915313579511073281412168994019014482962579259249872113252421175028654085885299087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G037082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P01AtanShifted_exact : atanS q11EdgeS003G037082P01AtanReduced = q11EdgeS003G037082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G037082P01AtanReduced q11EdgeS003G037082P01AtanRatio q11EdgeS003G037082P01AtanIndex q11EdgeS003G037082P01AtanSeries q11EdgeS003G037082P01AtanShifted
    q11EdgeS003G037082P01AtanIndex_exact q11EdgeS003G037082P01AtanRatio_exact q11EdgeS003G037082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G037082P01AtanSeries.lo = N3.frac (287627174564106484188733266727185968685023241882646898124353236932758493962576047617944733970445604083808722198009506471109634347662175473283874908569717789761) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61415f464ba4357a
  have hBridge9 : q11EdgeS003G037082P01AtanSeries.hi = N3.frac (287627174579730835683086305010653835675521009932025366271367232580765597206952263357921108264365181347761935328870016554256405501629338694537110894152683006911) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd50ebc00a60186a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (287627174564106484188733266727185968685023241882646898124353236932758493962576047617944733970445604083808722198009506471109634347662175473283874908569717789761 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (428786647842950758376844032726713653412323984879274486309289661990837658705552585782790122403186320563761463893788278104774158679236237542890825984452835163196232495881614961 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G037082P01AtanSeries.lo) = N3.frac (428786647842950758376844032726713653412323984879274486309289661990837658705552585782790122403186320563761463893788278104774158679236237542890825984452835163196232495881614961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (287627174579730835683086305010653835675521009932025366271367232580765597206952263357921108264365181347761935328870016554256405501629338694537110894152683006911 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (428786647844440812653187507169426586820487263606689651371187656921603225227997835850806176358915313579511073281412168994019014482962579259249872113252421175028654085885299087 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G037082P01AtanSeries.hi) = N3.frac (428786647844440812653187507169426586820487263606689651371187656921603225227997835850806176358915313579511073281412168994019014482962579259249872113252421175028654085885299087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G037082P01AtanShifted.lo = N3.frac (428786647842950758376844032726713653412323984879274486309289661990837658705552585782790122403186320563761463893788278104774158679236237542890825984452835163196232495881614961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b362b5648b47e68a
  have hBridge21 : q11EdgeS003G037082P01AtanShifted.hi = N3.frac (428786647844440812653187507169426586820487263606689651371187656921603225227997835850806176358915313579511073281412168994019014482962579259249872113252421175028654085885299087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b827b51425cf0b0b
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (428786647842950758376844032726713653412323984879274486309289661990837658705552585782790122403186320563761463893788278104774158679236237542890825984452835163196232495881614961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (428786647842950758376844032726713653412323984879274486309289661990837658705552585782790122403186320563761463893788278104774158679236237542890825984452835163196232495881614961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G037082P01AtanSeries.lo) = q11EdgeS003G037082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (428786647844440812653187507169426586820487263606689651371187656921603225227997835850806176358915313579511073281412168994019014482962579259249872113252421175028654085885299087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (428786647844440812653187507169426586820487263606689651371187656921603225227997835850806176358915313579511073281412168994019014482962579259249872113252421175028654085885299087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G037082P01AtanSeries.hi) = q11EdgeS003G037082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G037082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3cdf5c28e11fb5ba : q11EdgeS003G037082P01AtanPositive.lo = N3.frac (2144699238651169957343809007037839908393894160163524410616343712708687569681413458883483373385516614363453018496127063718228676123674320230428324773260350396469670328797591153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G037082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_001e30a9b3cd6fcb : q11EdgeS003G037082P01AtanPositive.hi = N3.frac (2144699238652660011628344141476812936831765446107250642556663854359675905839540645600160002166748305452798011289796529760743625854429881024487937086566014604418046559093688719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G037082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P01AtanPositive_exact : atanP q11EdgeS003G037082P01AtanMagnitude = q11EdgeS003G037082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G037082P01AtanMagnitude q11EdgeS003G037082P01AtanReduced q11EdgeS003G037082P01AtanShifted q11EdgeS003G037082P01AtanPositive
    q11EdgeS003G037082P01AtanReduced_exact q11EdgeS003G037082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P01AtanMagnitude = N3.frac (5006454248198532320063) (1341057245075000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1341057245075000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1341057245074999999999 rfl
  have hInt7 : (1 : Int) * 1341057245075000000000 < (5006454248198532320063 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3665397003123532320062 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G037082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G037082P01AtanShifted.lo = N3.frac (428786647842950758376844032726713653412323984879274486309289661990837658705552585782790122403186320563761463893788278104774158679236237542890825984452835163196232495881614961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b362b5648b47e68a
  have hBridge24 : q11EdgeS003G037082P01AtanShifted.hi = N3.frac (428786647844440812653187507169426586820487263606689651371187656921603225227997835850806176358915313579511073281412168994019014482962579259249872113252421175028654085885299087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b827b51425cf0b0b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (428786647844440812653187507169426586820487263606689651371187656921603225227997835850806176358915313579511073281412168994019014482962579259249872113252421175028654085885299087 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2144699238651169957343809007037839908393894160163524410616343712708687569681413458883483373385516614363453018496127063718228676123674320230428324773260350396469670328797591153 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G037082P01AtanShifted.hi) = N3.frac (2144699238651169957343809007037839908393894160163524410616343712708687569681413458883483373385516614363453018496127063718228676123674320230428324773260350396469670328797591153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (428786647842950758376844032726713653412323984879274486309289661990837658705552585782790122403186320563761463893788278104774158679236237542890825984452835163196232495881614961 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2144699238652660011628344141476812936831765446107250642556663854359675905839540645600160002166748305452798011289796529760743625854429881024487937086566014604418046559093688719 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G037082P01AtanShifted.lo) = N3.frac (2144699238652660011628344141476812936831765446107250642556663854359675905839540645600160002166748305452798011289796529760743625854429881024487937086566014604418046559093688719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G037082P01AtanPositive.lo = N3.frac (2144699238651169957343809007037839908393894160163524410616343712708687569681413458883483373385516614363453018496127063718228676123674320230428324773260350396469670328797591153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3cdf5c28e11fb5ba
  have hBridge46 : q11EdgeS003G037082P01AtanPositive.hi = N3.frac (2144699238652660011628344141476812936831765446107250642556663854359675905839540645600160002166748305452798011289796529760743625854429881024487937086566014604418046559093688719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_001e30a9b3cd6fcb
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2144699238651169957343809007037839908393894160163524410616343712708687569681413458883483373385516614363453018496127063718228676123674320230428324773260350396469670328797591153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2144699238651169957343809007037839908393894160163524410616343712708687569681413458883483373385516614363453018496127063718228676123674320230428324773260350396469670328797591153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G037082P01AtanShifted.hi) = q11EdgeS003G037082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2144699238652660011628344141476812936831765446107250642556663854359675905839540645600160002166748305452798011289796529760743625854429881024487937086566014604418046559093688719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2144699238652660011628344141476812936831765446107250642556663854359675905839540645600160002166748305452798011289796529760743625854429881024487937086566014604418046559093688719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G037082P01AtanShifted.lo) = q11EdgeS003G037082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G037082P01AtanValue_exact : atanI q11EdgeS003G037082P01AtanArgument = q11EdgeS003G037082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G037082P01AtanArgument q11EdgeS003G037082P01AtanMagnitude q11EdgeS003G037082P01AtanPositive q11EdgeS003G037082P01AtanValue
    q11EdgeS003G037082P01AtanMagnitude_exact q11EdgeS003G037082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P01AtanArgument = N3.frac (5006454248198532320063) (1341057245075000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1341057245075000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1341057245074999999999 rfl
  have hInt7 : (0 : Int) * 1341057245075000000000 ≤ (5006454248198532320063 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5006454248198532320063 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G037082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G037082P01AtanPositive.lo = N3.frac (2144699238651169957343809007037839908393894160163524410616343712708687569681413458883483373385516614363453018496127063718228676123674320230428324773260350396469670328797591153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3cdf5c28e11fb5ba
  have hBridge10 : q11EdgeS003G037082P01AtanPositive.hi = N3.frac (2144699238652660011628344141476812936831765446107250642556663854359675905839540645600160002166748305452798011289796529760743625854429881024487937086566014604418046559093688719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_001e30a9b3cd6fcb
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1439343034290 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2144699238651169957343809007037839908393894160163524410616343712708687569681413458883483373385516614363453018496127063718228676123674320230428324773260350396469670328797591153 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1492728025185766717348121446015056256654588623863781144499281110100193943349875113430314414250928682069696823219241076553342577538965849446703263707122667030328577462766665728 rfl
  have hInt13 : (2144699238651169957343809007037839908393894160163524410616343712708687569681413458883483373385516614363453018496127063718228676123674320230428324773260350396469670328797591153 : Int) * 1099511627776 < ((1439343034290 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 145603974066252288593479997247157119029840720180772782637106219631921021750664501288762266958186348584321962186602738986770659362249789776487664351360020969671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G037082P01AtanPositive.lo) = N3.frac (1439343034290) 1099511627776 := root129_rdn_cert (1439343034290 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1439343034292 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2144699238652660011628344141476812936831765446107250642556663854359675905839540645600160002166748305452798011289796529760743625854429881024487937086566014604418046559093688719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1492728037797576441864751034237038973326936895431549050599975348780380176741940534979385400884721327618182354327766460291088919677961656005716092370820885379257458715938258943 rfl
  have hInt17 : (2144699238652660011628344141476812936831765446107250642556663854359675905839540645600160002166748305452798011289796529760743625854429881024487937086566014604418046559093688719 : Int) * 1099511627776 ≤ (1439343034292 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 145603961454442564076850409025174402357492448613004876536411980951734788358599079739691280324393703035836431078077355249024317223253983217474835687661802620742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G037082P01AtanPositive.hi) = N3.frac (1439343034292) 1099511627776 := root129_rup_cert (1439343034292 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G037082P01AtanValue.lo = N3.frac (719671517145) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G037082P01AtanValue.hi = N3.frac (359835758573) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1439343034290 : Int) * 549755813888 = (719671517145 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G037082P01AtanPositive.lo) = q11EdgeS003G037082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1439343034292 : Int) * 274877906944 = (359835758573 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G037082P01AtanPositive.hi) = q11EdgeS003G037082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G037082P01 : EV := ⟨⟨((3433941035 : Rat) / 68719476736), ((13735764141 : Rat) / 274877906944)⟩, ⟨((371451298381 : Rat) / 549755813888), ((742902596763 : Rat) / 1099511627776)⟩, ⟨((719671517145 : Rat) / 549755813888), ((359835758573 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G037082P01AtU_exact : edge q11EdgeS003G037082P01U q11EdgeS003G037082Y = q11EdgeS003G037082P01 := by
  refine q11Edge082_exact q11EdgeS003G037082P01U q11EdgeS003G037082Y q11EdgeS003G037082P01LogArgument q11EdgeS003G037082P01AtanArgument q11EdgeS003G037082P01LogValue q11EdgeS003G037082P01AtanValue q11EdgeS003G037082P01
    q11EdgeS003G037082P01LogArgument_exact q11EdgeS003G037082P01AtanArgument_exact q11EdgeS003G037082P01LogValue_exact q11EdgeS003G037082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P01U = N3.frac (5006454248198532320063) (2637177745242703122500) := rfl
  have hBridge5 : q11EdgeS003G037082Y = N3.frac (536422898030000000) (1054871098097081249) := rfl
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
  have hInt17 : 0 < (2637177745242703122500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2637177745242703122499 rfl
  have hInt18 : (0 : Int) * 2637177745242703122500 ≤ (5006454248198532320063 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5006454248198532320063 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G037082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1054871098097081249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1054871098097081248 rfl
  have hInt22 : (0 : Int) * 1054871098097081249 ≤ (536422898030000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 536422898030000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G037082P01LogValue.lo = N3.frac (371451298381) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G037082P01LogValue.hi = N3.frac (742902596763) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (371451298381 : Int) * (549755813888 : Int) = (371451298381 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P01LogValue.lo) = N3.frac (371451298381) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (742902596763 : Int) * (1099511627776 : Int) = (742902596763 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P01LogValue.hi) = N3.frac (742902596763) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G037082P01AtanValue.lo = N3.frac (719671517145) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G037082P01AtanValue.hi = N3.frac (359835758573) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((371451298381 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-178304515507 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P01LogValue.lo) - (1 : Rat)) = N3.frac (-178304515507) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2637177745242703122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1449803797703222975203146465280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5006454248198532320063 : Int) * (-178304515507 : Int) * (1449803797703222975203146465280000 : Int) = (-892673399133001232877313870716941 : Int) * 2637177745242703122500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P01LogValue.lo) - (1 : Rat))) = N3.frac (-892673399133001232877313870716941) (1449803797703222975203146465280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4530636867822571797509832704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (536422898030000000 : Int) * (719671517145 : Int) * (4530636867822571797509832704 : Int) = (3016002194191935404096484375 : Int) * 1054871098097081249 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G037082Y * q11EdgeS003G037082P01AtanValue.lo) = N3.frac (3016002194191935404096484375) (4530636867822571797509832704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1449803797703222975203146465280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4530636867822571797509832704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1449803797703222975203146465280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-892673399133001232877313870716941 : Int) * 4530636867822571797509832704 + (3016002194191935404096484375 : Int) * 1449803797703222975203146465280000) * (1449803797703222975203146465280000 : Int) = (72447303008418096433561129283059 : Int) * 1449803797703222975203146465280000 * 4530636867822571797509832704 := rfl
  have hBridge57 : ((q11EdgeS003G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P01AtanValue.lo)) = N3.frac (72447303008418096433561129283059) (1449803797703222975203146465280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((742902596763 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-356609031013 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P01LogValue.hi) - (1 : Rat)) = N3.frac (-356609031013) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2637177745242703122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2899607595406445950406292930560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5006454248198532320063 : Int) * (-356609031013 : Int) * (2899607595406445950406292930560000 : Int) = (-1785346798260996011506429209113819 : Int) * 2637177745242703122500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P01LogValue.hi) - (1 : Rat))) = N3.frac (-1785346798260996011506429209113819) (2899607595406445950406292930560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2265318433911285898754916352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (536422898030000000 : Int) * (359835758573 : Int) * (2265318433911285898754916352 : Int) = (1508001097098063103993671875 : Int) * 1054871098097081249 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G037082Y * q11EdgeS003G037082P01AtanValue.hi) = N3.frac (1508001097098063103993671875) (2265318433911285898754916352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2899607595406445950406292930560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2265318433911285898754916352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2899607595406445950406292930560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1785346798260996011506429209113819 : Int) * 2265318433911285898754916352 + (1508001097098063103993671875 : Int) * 2899607595406445950406292930560000) * (2899607595406445950406292930560000 : Int) = (144894606024524761605470790886181 : Int) * 2899607595406445950406292930560000 * 2265318433911285898754916352 := rfl
  have hBridge77 : ((q11EdgeS003G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P01AtanValue.hi)) = N3.frac (144894606024524761605470790886181) (2899607595406445950406292930560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1449803797703222975203146465280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (54943056560 : Int) * 1449803797703222975203146465280000 ≤ (72447303008418096433561129283059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 655905019562183762573864713846784 rfl
  have hInt80 : (72447303008418096433561129283059 : Int) * 1099511627776 < ((54943056560 : Int)+1) * 1449803797703222975203146465280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 793898778141039212629281751433215 rfl
  have hBridge81 : (rdn ((q11EdgeS003G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P01AtanValue.lo))) = N3.frac (54943056560) 1099511627776 := root129_rdn_cert (54943056560 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2899607595406445950406292930560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((54943056564 : Int)-1) * 2899607595406445950406292930560000 < (144894606024524761605470790886181 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1066657981674291079181865588883455 rfl
  have hInt84 : (144894606024524761605470790886181 : Int) * 1099511627776 ≤ (54943056564 : Int) * 2899607595406445950406292930560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1832949613732154871224427341676544 rfl
  have hBridge85 : (rup ((q11EdgeS003G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P01AtanValue.hi))) = N3.frac (54943056564) 1099511627776 := root129_rup_cert (54943056564 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G037082P01.g.lo = N3.frac (3433941035) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (54943056560 : Int) * 68719476736 = (3433941035 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P01AtanValue.lo))) = q11EdgeS003G037082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G037082P01.g.hi = N3.frac (13735764141) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (54943056564 : Int) * 274877906944 = (13735764141 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P01AtanValue.hi))) = q11EdgeS003G037082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G037082P01.l.lo = N3.frac (371451298381) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (371451298381 : Int) * 549755813888 = (371451298381 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P01LogValue.lo) = q11EdgeS003G037082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G037082P01.l.hi = N3.frac (742902596763) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (742902596763 : Int) * 1099511627776 = (742902596763 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P01LogValue.hi) = q11EdgeS003G037082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G037082P01.a.lo = N3.frac (719671517145) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (719671517145 : Int) * 549755813888 = (719671517145 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G037082P01AtanValue.lo = q11EdgeS003G037082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G037082P01.a.hi = N3.frac (359835758573) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (359835758573 : Int) * 274877906944 = (359835758573 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G037082P01AtanValue.hi = q11EdgeS003G037082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G037082P01_exact : edge (q11EdgeS003G037082X - pinnedEdge 1) q11EdgeS003G037082Y = q11EdgeS003G037082P01 := by
  rw [q11EdgeS003G037082P01U_exact]
  exact q11EdgeS003G037082P01AtU_exact

end Li2Lean.P0.Q11Data
end
