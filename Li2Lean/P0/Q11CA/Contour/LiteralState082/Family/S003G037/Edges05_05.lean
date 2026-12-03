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
def q11EdgeS003G037082P05U : Rat := ((3687865375577180758813 : Rat) / 2637177745242703122500)
def q11EdgeS003G037082P05LogArgument : Rat := ((15398785562949169108174140228093950477168969 : Rat) / 6954706460003387571656922330671250006250000)
def q11EdgeS003G037082P05AtanArgument : Rat := ((3687865375577180758813 : Rat) / 1341057245075000000000)
theorem q11EdgeS003G037082P05U_exact : q11EdgeS003G037082X - pinnedEdge 5 = q11EdgeS003G037082P05U := by
  have hBridge1 : q11EdgeS003G037082X = N3.frac (11990791805329091982001) (5274355490485406245000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2637177745242703122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11990791805329091982001 : Int) * 32 - (28 : Int) * 5274355490485406245000) * (2637177745242703122500 : Int) = (3687865375577180758813 : Int) * 5274355490485406245000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G037082X - pinnedEdge 5) = N3.frac (3687865375577180758813) (2637177745242703122500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G037082P05U = N3.frac (3687865375577180758813) (2637177745242703122500) := rfl
  have hInt9 : (2637177745242703122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2637177745242703122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3687865375577180758813 : Int) * 2637177745242703122500 = (3687865375577180758813 : Int) * 2637177745242703122500 := rfl
  have hBridge12 : (q11EdgeS003G037082X - pinnedEdge 5) = q11EdgeS003G037082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G037082P05LogArgument_exact : q11EdgeS003G037082P05U ^ 2 + q11EdgeS003G037082Y ^ 2 = q11EdgeS003G037082P05LogArgument := by
  have hBridge1 : q11EdgeS003G037082P05U = N3.frac (3687865375577180758813) (2637177745242703122500) := rfl
  have hInt2 : (2637177745242703122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2637177745242703122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6954706460003387571656922330671250006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3687865375577180758813 : Int) * (3687865375577180758813 : Int) * (6954706460003387571656922330671250006250000 : Int) = (13600351028381020496418515228093950477168969 : Int) * 2637177745242703122500 * 2637177745242703122500 := rfl
  have hBridge6 : (q11EdgeS003G037082P05U * q11EdgeS003G037082P05U) = N3.frac (13600351028381020496418515228093950477168969) (6954706460003387571656922330671250006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P05U ^ 2) = (q11EdgeS003G037082P05U * q11EdgeS003G037082P05U) := pow_two q11EdgeS003G037082P05U
  have hBridge8 : (q11EdgeS003G037082P05U ^ 2) = N3.frac (13600351028381020496418515228093950477168969) (6954706460003387571656922330671250006250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((13600351028381020496418515228093950477168969 : Int) * 1112753033600542011465107572907400001 + (287749525530903777880900000000000000 : Int) * 6954706460003387571656922330671250006250000) * (6954706460003387571656922330671250006250000 : Int) = (15398785562949169108174140228093950477168969 : Int) * 6954706460003387571656922330671250006250000 * 1112753033600542011465107572907400001 := rfl
  have hBridge21 : ((q11EdgeS003G037082P05U ^ 2) + (q11EdgeS003G037082Y ^ 2)) = N3.frac (15398785562949169108174140228093950477168969) (6954706460003387571656922330671250006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G037082P05LogArgument = N3.frac (15398785562949169108174140228093950477168969) (6954706460003387571656922330671250006250000) := rfl
  have hInt23 : (6954706460003387571656922330671250006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6954706460003387571656922330671250006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15398785562949169108174140228093950477168969 : Int) * 6954706460003387571656922330671250006250000 = (15398785562949169108174140228093950477168969 : Int) * 6954706460003387571656922330671250006250000 := rfl
  have hBridge26 : ((q11EdgeS003G037082P05U ^ 2) + (q11EdgeS003G037082Y ^ 2)) = q11EdgeS003G037082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G037082P05AtanArgument_exact : q11EdgeS003G037082P05U / q11EdgeS003G037082Y = q11EdgeS003G037082P05AtanArgument := by
  have hBridge1 : q11EdgeS003G037082P05U = N3.frac (3687865375577180758813) (2637177745242703122500) := rfl
  have hBridge2 : q11EdgeS003G037082Y = N3.frac (536422898030000000) (1054871098097081249) := rfl
  have hInt3 : (2637177745242703122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1341057245075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (536422898030000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3687865375577180758813 : Int) * 1054871098097081249 * (1341057245075000000000 : Int) = (3687865375577180758813 : Int) * 2637177745242703122500 * (536422898030000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G037082P05U / q11EdgeS003G037082Y) = N3.frac (3687865375577180758813) (1341057245075000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G037082P05AtanArgument = N3.frac (3687865375577180758813) (1341057245075000000000) := rfl
  have hInt10 : (1341057245075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1341057245075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3687865375577180758813 : Int) * 1341057245075000000000 = (3687865375577180758813 : Int) * 1341057245075000000000 := rfl
  have hBridge13 : (q11EdgeS003G037082P05U / q11EdgeS003G037082Y) = q11EdgeS003G037082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G037082P05LogK : Int := 1
def q11EdgeS003G037082P05LogDown : Rat := ((4754857791 : Rat) / 4294967296)
def q11EdgeS003G037082P05LogUp : Rat := ((1217243594497 : Rat) / 1099511627776)
def q11EdgeS003G037082P05LogY : Rat := ((459890495 : Rat) / 9049825087)
theorem q11EdgeS003G037082P05LogK_exact : logRed q11EdgeS003G037082P05LogArgument = q11EdgeS003G037082P05LogK := by
  have hBridge1 : q11EdgeS003G037082P05LogArgument = N3.frac (15398785562949169108174140228093950477168969) (6954706460003387571656922330671250006250000) := rfl
  have hInt2 : (6954706460003387571656922330671250006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-364160069951303120427526943709937195312871 : Int) * 15398785562949169108174140228093950477168969 + (806306184167254501605086274745139567223086 : Int) * 6954706460003387571656922330671250006250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G037082P05LogArgument.num = (15398785562949169108174140228093950477168969 : Int) ∧ q11EdgeS003G037082P05LogArgument.den = (6954706460003387571656922330671250006250000 : Nat) := N3.canonical hInt2 (-364160069951303120427526943709937195312871) (806306184167254501605086274745139567223086) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 15398785562949169108174140228093950477168969 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (15398785562949169108174140228093950477168969 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 15398785562949169108174140228093950477168969 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6954706460003387571656922330671250006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6954706460003387571656922330671250006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6954706460003387571656922330671250006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6954706460003387571656922330671250006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (13909412920006775143313844661342500012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15398785562949169108174140228093950477168969 : Int) * 1 * (13909412920006775143313844661342500012500000 : Int) = (15398785562949169108174140228093950477168969 : Int) * 6954706460003387571656922330671250006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G037082P05LogArgument / pow2z (1 : Int)) = N3.frac (15398785562949169108174140228093950477168969) (13909412920006775143313844661342500012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (13909412920006775143313844661342500012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13909412920006775143313844661342500012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (15398785562949169108174140228093950477168969 : Int) * 3 ≤ (4 : Int) * 13909412920006775143313844661342500012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9441294991179593248732957961088148618493093 rfl
  have hBridge42 : (q11EdgeS003G037082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (13909412920006775143313844661342500012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13909412920006775143313844661342500012499999 rfl
  have hInt45 : (2 : Int) * 13909412920006775143313844661342500012500000 ≤ (15398785562949169108174140228093950477168969 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18377530848833957037894731361596851406506907 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G037082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G037082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G037082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 15398785562949169108174140228093950477168969 : Int) - (Nat.log2 6954706460003387571656922330671250006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G037082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G037082P05LogDown_exact : rdn (q11EdgeS003G037082P05LogArgument / pow2z q11EdgeS003G037082P05LogK) = q11EdgeS003G037082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G037082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G037082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G037082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P05LogArgument = N3.frac (15398785562949169108174140228093950477168969) (6954706460003387571656922330671250006250000) := rfl
  have hInt10 : (6954706460003387571656922330671250006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13909412920006775143313844661342500012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15398785562949169108174140228093950477168969 : Int) * 1 * (13909412920006775143313844661342500012500000 : Int) = (15398785562949169108174140228093950477168969 : Int) * 6954706460003387571656922330671250006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P05LogArgument / pow2z q11EdgeS003G037082P05LogK) = N3.frac (15398785562949169108174140228093950477168969) (13909412920006775143313844661342500012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13909412920006775143313844661342500012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1217243594496 : Int) * 13909412920006775143313844661342500012500000 ≤ (15398785562949169108174140228093950477168969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13659153154673332846938882823960098185682944 rfl
  have hInt18 : (15398785562949169108174140228093950477168969 : Int) * 1099511627776 < ((1217243594496 : Int)+1) * 13909412920006775143313844661342500012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250259765333442296374961837382401826817055 rfl
  have hBridge19 : (rdn (q11EdgeS003G037082P05LogArgument / pow2z q11EdgeS003G037082P05LogK)) = N3.frac (1217243594496) 1099511627776 := root129_rdn_cert (1217243594496 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G037082P05LogDown = N3.frac (4754857791) (4294967296) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1217243594496 : Int) * 4294967296 = (4754857791 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G037082P05LogArgument / pow2z q11EdgeS003G037082P05LogK)) = q11EdgeS003G037082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G037082P05LogUp_exact : rup (q11EdgeS003G037082P05LogArgument / pow2z q11EdgeS003G037082P05LogK) = q11EdgeS003G037082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G037082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G037082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G037082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P05LogArgument = N3.frac (15398785562949169108174140228093950477168969) (6954706460003387571656922330671250006250000) := rfl
  have hInt10 : (6954706460003387571656922330671250006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13909412920006775143313844661342500012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15398785562949169108174140228093950477168969 : Int) * 1 * (13909412920006775143313844661342500012500000 : Int) = (15398785562949169108174140228093950477168969 : Int) * 6954706460003387571656922330671250006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P05LogArgument / pow2z q11EdgeS003G037082P05LogK) = N3.frac (15398785562949169108174140228093950477168969) (13909412920006775143313844661342500012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13909412920006775143313844661342500012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1217243594497 : Int)-1) * 13909412920006775143313844661342500012500000 < (15398785562949169108174140228093950477168969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13659153154673332846938882823960098185682943 rfl
  have hInt18 : (15398785562949169108174140228093950477168969 : Int) * 1099511627776 ≤ (1217243594497 : Int) * 13909412920006775143313844661342500012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 250259765333442296374961837382401826817056 rfl
  have hBridge19 : (rup (q11EdgeS003G037082P05LogArgument / pow2z q11EdgeS003G037082P05LogK)) = N3.frac (1217243594497) 1099511627776 := root129_rup_cert (1217243594497 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G037082P05LogUp = N3.frac (1217243594497) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1217243594497 : Int) * 1099511627776 = (1217243594497 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G037082P05LogArgument / pow2z q11EdgeS003G037082P05LogK)) = q11EdgeS003G037082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G037082P05LogY_exact : logCoordinate q11EdgeS003G037082P05LogDown = q11EdgeS003G037082P05LogY := by
  have hBridge1 : q11EdgeS003G037082P05LogDown = N3.frac (4754857791) (4294967296) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((4754857791 : Int) * 1 - (1 : Int) * 4294967296) * (4294967296 : Int) = (459890495 : Int) * 4294967296 * 1 := rfl
  have hBridge7 : (q11EdgeS003G037082P05LogDown - (1 : Rat)) = N3.frac (459890495) (4294967296) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((4754857791 : Int) * 1 + (1 : Int) * 4294967296) * (4294967296 : Int) = (9049825087 : Int) * 4294967296 * 1 := rfl
  have hBridge13 : (q11EdgeS003G037082P05LogDown + (1 : Rat)) = N3.frac (9049825087) (4294967296) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9049825087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9049825087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (459890495 : Int) * 4294967296 * (9049825087 : Int) = (459890495 : Int) * 4294967296 * (9049825087 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G037082P05LogDown - (1 : Rat)) / (q11EdgeS003G037082P05LogDown + (1 : Rat))) = N3.frac (459890495) (9049825087) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G037082P05LogDown = ((q11EdgeS003G037082P05LogDown - (1 : Rat)) / (q11EdgeS003G037082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G037082P05LogDown = N3.frac (459890495) (9049825087) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G037082P05LogY = N3.frac (459890495) (9049825087) := rfl
  have hInt23 : (9049825087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9049825087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (459890495 : Int) * 9049825087 = (459890495 : Int) * 9049825087 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G037082P05LogDown = q11EdgeS003G037082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G037082P05LogH0 : Rat := ((2555696934289663249208456458302673140767485404162673285189906784704557853441742427190405642373515595132 : Rat) / 2553495448066587690263499112832164948802435354651937048510128004329756302708136581148575775043748962357)
def q11EdgeS003G037082P05LogH1 : Rat := ((10408954367686136887232592811873578504045423638423852149162327805567835984404173511 : Rat) / 31178464098177710546033579488573298883428240792465525156864799221107682579831324853)
def q11EdgeS003G037082P05LogH2 : Rat := ((381396158622349757565341729116135028491074852669994125993654112 : Rat) / 1903462612900665334539345940185675859374560074423065048293746185)
def q11EdgeS003G037082P05LogH3 : Rat := ((665379176859961887677686416604460102381039 : Rat) / 4648298142335230351957154128336458446504373)
def q11EdgeS003G037082P05LogH4 : Rat := ((902796168564762238484 : Rat) / 8108034076424161199331)
def q11EdgeS003G037082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G037082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G037082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G037082P05LogP1 : Rat := ((211499267391345025 : Rat) / 81899334105294557569)
def q11EdgeS003G037082P05LogP2 : Rat := ((44731940107075661016344278592250625 : Rat) / 6707500926890664288538461945651455189761)
def q11EdgeS003G037082P05LogP3 : Rat := ((9460772561640026037999317179237576182083160646890625 : Rat) / 549339859422991438539493777831363884379382416860913433851009)
def q11EdgeS003G037082P05LogP4 : Rat := ((2000946465743004099552099760750748712858905741777352072108302812890625 : Rat) / 44990568684239120557047012249023519312306263769791522592878498154556540519237121)
def q11EdgeS003G037082P05LogP5 : Rat := ((423198711593946422093121710623977692144347812610487529440338580633430905690126962890625 : Rat) / 3684697616257702294752523972340786361908276125038870199870314580562418907226748313345708189096318849)
def q11EdgeS003G037082P05LogP6 : Rat := ((89506217463080780278668599941450662685064536091843567324019087506808570095062515411378767217480712890625 : Rat) / 301774281150871995589907112768227866090260276999465242627279211141514828868048179873517732861587897500623649132010318081)
theorem q11EdgeS003G037082P05LogH6_exact : hsum (q11EdgeS003G037082P05LogY ^ 2) 6 0 = q11EdgeS003G037082P05LogH6 := by
  have hBridge1 : q11EdgeS003G037082P05LogY = N3.frac (459890495) (9049825087) := rfl
  have hInt2 : (9049825087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9049825087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (81899334105294557569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (459890495 : Int) * (459890495 : Int) * (81899334105294557569 : Int) = (211499267391345025 : Int) * 9049825087 * 9049825087 := rfl
  have hBridge6 : (q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogY) = N3.frac (211499267391345025) (81899334105294557569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P05LogY ^ 2) = (q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogY) := pow_two q11EdgeS003G037082P05LogY
  have hBridge8 : (q11EdgeS003G037082P05LogY ^ 2) = N3.frac (211499267391345025) (81899334105294557569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G037082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G037082P05LogH5_exact : hsum (q11EdgeS003G037082P05LogY ^ 2) 5 1 = q11EdgeS003G037082P05LogH5 := by
  have hBridge1 : q11EdgeS003G037082P05LogY = N3.frac (459890495) (9049825087) := rfl
  have hInt2 : (9049825087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9049825087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (81899334105294557569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (459890495 : Int) * (459890495 : Int) * (81899334105294557569 : Int) = (211499267391345025 : Int) * 9049825087 * 9049825087 := rfl
  have hBridge6 : (q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogY) = N3.frac (211499267391345025) (81899334105294557569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P05LogY ^ 2) = (q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogY) := pow_two q11EdgeS003G037082P05LogY
  have hBridge8 : (q11EdgeS003G037082P05LogY ^ 2) = N3.frac (211499267391345025) (81899334105294557569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (81899334105294557569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (211499267391345025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 81899334105294557569 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G037082P05LogY ^ 2) * q11EdgeS003G037082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G037082P05LogY ^ 2) * q11EdgeS003G037082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G037082P05LogY ^ 2) * q11EdgeS003G037082P05LogH6)) = q11EdgeS003G037082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P05LogY ^ 2) 5 0 q11EdgeS003G037082P05LogH6 q11EdgeS003G037082P05LogH5 q11EdgeS003G037082P05LogH6_exact hBridge32
theorem q11EdgeS003G037082P05LogH4_exact : hsum (q11EdgeS003G037082P05LogY ^ 2) 4 2 = q11EdgeS003G037082P05LogH4 := by
  have hBridge1 : q11EdgeS003G037082P05LogY = N3.frac (459890495) (9049825087) := rfl
  have hInt2 : (9049825087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9049825087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (81899334105294557569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (459890495 : Int) * (459890495 : Int) * (81899334105294557569 : Int) = (211499267391345025 : Int) * 9049825087 * 9049825087 := rfl
  have hBridge6 : (q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogY) = N3.frac (211499267391345025) (81899334105294557569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P05LogY ^ 2) = (q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogY) := pow_two q11EdgeS003G037082P05LogY
  have hBridge8 : (q11EdgeS003G037082P05LogY ^ 2) = N3.frac (211499267391345025) (81899334105294557569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P05LogH4 = N3.frac (902796168564762238484) (8108034076424161199331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (81899334105294557569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (900892675158240133259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (211499267391345025 : Int) * (1 : Int) * (900892675158240133259 : Int) = (211499267391345025 : Int) * 81899334105294557569 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G037082P05LogY ^ 2) * q11EdgeS003G037082P05LogH5) = N3.frac (211499267391345025) (900892675158240133259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (900892675158240133259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8108034076424161199331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 900892675158240133259 + (211499267391345025 : Int) * 9) * (8108034076424161199331 : Int) = (902796168564762238484 : Int) * 9 * 900892675158240133259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G037082P05LogY ^ 2) * q11EdgeS003G037082P05LogH5)) = N3.frac (902796168564762238484) (8108034076424161199331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8108034076424161199331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8108034076424161199331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (902796168564762238484 : Int) * 8108034076424161199331 = (902796168564762238484 : Int) * 8108034076424161199331 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G037082P05LogY ^ 2) * q11EdgeS003G037082P05LogH5)) = q11EdgeS003G037082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P05LogY ^ 2) 4 1 q11EdgeS003G037082P05LogH5 q11EdgeS003G037082P05LogH4 q11EdgeS003G037082P05LogH5_exact hBridge32
theorem q11EdgeS003G037082P05LogH3_exact : hsum (q11EdgeS003G037082P05LogY ^ 2) 3 3 = q11EdgeS003G037082P05LogH3 := by
  have hBridge1 : q11EdgeS003G037082P05LogY = N3.frac (459890495) (9049825087) := rfl
  have hInt2 : (9049825087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9049825087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (81899334105294557569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (459890495 : Int) * (459890495 : Int) * (81899334105294557569 : Int) = (211499267391345025 : Int) * 9049825087 * 9049825087 := rfl
  have hBridge6 : (q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogY) = N3.frac (211499267391345025) (81899334105294557569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P05LogY ^ 2) = (q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogY) := pow_two q11EdgeS003G037082P05LogY
  have hBridge8 : (q11EdgeS003G037082P05LogY ^ 2) = N3.frac (211499267391345025) (81899334105294557569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P05LogH3 = N3.frac (665379176859961887677686416604460102381039) (4648298142335230351957154128336458446504373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P05LogH4 = N3.frac (902796168564762238484) (8108034076424161199331) := rfl
  have hInt19 : (81899334105294557569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8108034076424161199331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (664042591762175764565307732619494063786339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (211499267391345025 : Int) * (902796168564762238484 : Int) * (664042591762175764565307732619494063786339 : Int) = (190940728255160444625526283566576942100 : Int) * 81899334105294557569 * 8108034076424161199331 := rfl
  have hBridge23 : ((q11EdgeS003G037082P05LogY ^ 2) * q11EdgeS003G037082P05LogH4) = N3.frac (190940728255160444625526283566576942100) (664042591762175764565307732619494063786339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (664042591762175764565307732619494063786339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4648298142335230351957154128336458446504373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 664042591762175764565307732619494063786339 + (190940728255160444625526283566576942100 : Int) * 7) * (4648298142335230351957154128336458446504373 : Int) = (665379176859961887677686416604460102381039 : Int) * 7 * 664042591762175764565307732619494063786339 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G037082P05LogY ^ 2) * q11EdgeS003G037082P05LogH4)) = N3.frac (665379176859961887677686416604460102381039) (4648298142335230351957154128336458446504373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4648298142335230351957154128336458446504373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4648298142335230351957154128336458446504373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (665379176859961887677686416604460102381039 : Int) * 4648298142335230351957154128336458446504373 = (665379176859961887677686416604460102381039 : Int) * 4648298142335230351957154128336458446504373 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G037082P05LogY ^ 2) * q11EdgeS003G037082P05LogH4)) = q11EdgeS003G037082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P05LogY ^ 2) 3 2 q11EdgeS003G037082P05LogH4 q11EdgeS003G037082P05LogH3 q11EdgeS003G037082P05LogH4_exact hBridge32
theorem q11EdgeS003G037082P05LogH2_exact : hsum (q11EdgeS003G037082P05LogY ^ 2) 2 4 = q11EdgeS003G037082P05LogH2 := by
  have hBridge1 : q11EdgeS003G037082P05LogY = N3.frac (459890495) (9049825087) := rfl
  have hInt2 : (9049825087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9049825087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (81899334105294557569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (459890495 : Int) * (459890495 : Int) * (81899334105294557569 : Int) = (211499267391345025 : Int) * 9049825087 * 9049825087 := rfl
  have hBridge6 : (q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogY) = N3.frac (211499267391345025) (81899334105294557569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P05LogY ^ 2) = (q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogY) := pow_two q11EdgeS003G037082P05LogY
  have hBridge8 : (q11EdgeS003G037082P05LogY ^ 2) = N3.frac (211499267391345025) (81899334105294557569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P05LogH2 = N3.frac (381396158622349757565341729116135028491074852669994125993654112) (1903462612900665334539345940185675859374560074423065048293746185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P05LogH3 = N3.frac (665379176859961887677686416604460102381039) (4648298142335230351957154128336458446504373) := rfl
  have hInt19 : (81899334105294557569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4648298142335230351957154128336458446504373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (380692522580133066907869188037135171874912014884613009658749237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (211499267391345025 : Int) * (665379176859961887677686416604460102381039 : Int) * (380692522580133066907869188037135171874912014884613009658749237 : Int) = (140727208443338131494508215799971323232567557076223266980975 : Int) * 81899334105294557569 * 4648298142335230351957154128336458446504373 := rfl
  have hBridge23 : ((q11EdgeS003G037082P05LogY ^ 2) * q11EdgeS003G037082P05LogH3) = N3.frac (140727208443338131494508215799971323232567557076223266980975) (380692522580133066907869188037135171874912014884613009658749237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (380692522580133066907869188037135171874912014884613009658749237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1903462612900665334539345940185675859374560074423065048293746185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 380692522580133066907869188037135171874912014884613009658749237 + (140727208443338131494508215799971323232567557076223266980975 : Int) * 5) * (1903462612900665334539345940185675859374560074423065048293746185 : Int) = (381396158622349757565341729116135028491074852669994125993654112 : Int) * 5 * 380692522580133066907869188037135171874912014884613009658749237 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G037082P05LogY ^ 2) * q11EdgeS003G037082P05LogH3)) = N3.frac (381396158622349757565341729116135028491074852669994125993654112) (1903462612900665334539345940185675859374560074423065048293746185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1903462612900665334539345940185675859374560074423065048293746185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1903462612900665334539345940185675859374560074423065048293746185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (381396158622349757565341729116135028491074852669994125993654112 : Int) * 1903462612900665334539345940185675859374560074423065048293746185 = (381396158622349757565341729116135028491074852669994125993654112 : Int) * 1903462612900665334539345940185675859374560074423065048293746185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G037082P05LogY ^ 2) * q11EdgeS003G037082P05LogH3)) = q11EdgeS003G037082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P05LogY ^ 2) 2 3 q11EdgeS003G037082P05LogH3 q11EdgeS003G037082P05LogH2 q11EdgeS003G037082P05LogH3_exact hBridge32
theorem q11EdgeS003G037082P05LogH1_exact : hsum (q11EdgeS003G037082P05LogY ^ 2) 1 5 = q11EdgeS003G037082P05LogH1 := by
  have hBridge1 : q11EdgeS003G037082P05LogY = N3.frac (459890495) (9049825087) := rfl
  have hInt2 : (9049825087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9049825087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (81899334105294557569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (459890495 : Int) * (459890495 : Int) * (81899334105294557569 : Int) = (211499267391345025 : Int) * 9049825087 * 9049825087 := rfl
  have hBridge6 : (q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogY) = N3.frac (211499267391345025) (81899334105294557569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P05LogY ^ 2) = (q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogY) := pow_two q11EdgeS003G037082P05LogY
  have hBridge8 : (q11EdgeS003G037082P05LogY ^ 2) = N3.frac (211499267391345025) (81899334105294557569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P05LogH1 = N3.frac (10408954367686136887232592811873578504045423638423852149162327805567835984404173511) (31178464098177710546033579488573298883428240792465525156864799221107682579831324853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P05LogH2 = N3.frac (381396158622349757565341729116135028491074852669994125993654112) (1903462612900665334539345940185675859374560074423065048293746185) := rfl
  have hInt19 : (81899334105294557569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1903462612900665334539345940185675859374560074423065048293746185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31178464098177710546033579488573298883428240792465525156864799221107682579831324853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (211499267391345025 : Int) * (381396158622349757565341729116135028491074852669994125993654112 : Int) * (31178464098177710546033579488573298883428240792465525156864799221107682579831324853 : Int) = (16133001626900038554732982349145542902676707602010430207394731865275124460398560 : Int) * 81899334105294557569 * 1903462612900665334539345940185675859374560074423065048293746185 := rfl
  have hBridge23 : ((q11EdgeS003G037082P05LogY ^ 2) * q11EdgeS003G037082P05LogH2) = N3.frac (16133001626900038554732982349145542902676707602010430207394731865275124460398560) (31178464098177710546033579488573298883428240792465525156864799221107682579831324853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31178464098177710546033579488573298883428240792465525156864799221107682579831324853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31178464098177710546033579488573298883428240792465525156864799221107682579831324853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31178464098177710546033579488573298883428240792465525156864799221107682579831324853 + (16133001626900038554732982349145542902676707602010430207394731865275124460398560 : Int) * 3) * (31178464098177710546033579488573298883428240792465525156864799221107682579831324853 : Int) = (10408954367686136887232592811873578504045423638423852149162327805567835984404173511 : Int) * 3 * 31178464098177710546033579488573298883428240792465525156864799221107682579831324853 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G037082P05LogY ^ 2) * q11EdgeS003G037082P05LogH2)) = N3.frac (10408954367686136887232592811873578504045423638423852149162327805567835984404173511) (31178464098177710546033579488573298883428240792465525156864799221107682579831324853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31178464098177710546033579488573298883428240792465525156864799221107682579831324853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31178464098177710546033579488573298883428240792465525156864799221107682579831324853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10408954367686136887232592811873578504045423638423852149162327805567835984404173511 : Int) * 31178464098177710546033579488573298883428240792465525156864799221107682579831324853 = (10408954367686136887232592811873578504045423638423852149162327805567835984404173511 : Int) * 31178464098177710546033579488573298883428240792465525156864799221107682579831324853 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G037082P05LogY ^ 2) * q11EdgeS003G037082P05LogH2)) = q11EdgeS003G037082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P05LogY ^ 2) 1 4 q11EdgeS003G037082P05LogH2 q11EdgeS003G037082P05LogH1 q11EdgeS003G037082P05LogH2_exact hBridge32
theorem q11EdgeS003G037082P05LogH0_exact : hsum (q11EdgeS003G037082P05LogY ^ 2) 0 6 = q11EdgeS003G037082P05LogH0 := by
  have hBridge1 : q11EdgeS003G037082P05LogY = N3.frac (459890495) (9049825087) := rfl
  have hInt2 : (9049825087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9049825087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (81899334105294557569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (459890495 : Int) * (459890495 : Int) * (81899334105294557569 : Int) = (211499267391345025 : Int) * 9049825087 * 9049825087 := rfl
  have hBridge6 : (q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogY) = N3.frac (211499267391345025) (81899334105294557569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P05LogY ^ 2) = (q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogY) := pow_two q11EdgeS003G037082P05LogY
  have hBridge8 : (q11EdgeS003G037082P05LogY ^ 2) = N3.frac (211499267391345025) (81899334105294557569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P05LogH0 = N3.frac (2555696934289663249208456458302673140767485404162673285189906784704557853441742427190405642373515595132) (2553495448066587690263499112832164948802435354651937048510128004329756302708136581148575775043748962357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P05LogH1 = N3.frac (10408954367686136887232592811873578504045423638423852149162327805567835984404173511) (31178464098177710546033579488573298883428240792465525156864799221107682579831324853) := rfl
  have hInt19 : (81899334105294557569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31178464098177710546033579488573298883428240792465525156864799221107682579831324853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2553495448066587690263499112832164948802435354651937048510128004329756302708136581148575775043748962357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (211499267391345025 : Int) * (10408954367686136887232592811873578504045423638423852149162327805567835984404173511 : Int) * (2553495448066587690263499112832164948802435354651937048510128004329756302708136581148575775043748962357 : Int) = (2201486223075558944957345470508191965050049510736236679778780374801550733605846041829867329766632775 : Int) * 81899334105294557569 * 31178464098177710546033579488573298883428240792465525156864799221107682579831324853 := rfl
  have hBridge23 : ((q11EdgeS003G037082P05LogY ^ 2) * q11EdgeS003G037082P05LogH1) = N3.frac (2201486223075558944957345470508191965050049510736236679778780374801550733605846041829867329766632775) (2553495448066587690263499112832164948802435354651937048510128004329756302708136581148575775043748962357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2553495448066587690263499112832164948802435354651937048510128004329756302708136581148575775043748962357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2553495448066587690263499112832164948802435354651937048510128004329756302708136581148575775043748962357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2553495448066587690263499112832164948802435354651937048510128004329756302708136581148575775043748962357 + (2201486223075558944957345470508191965050049510736236679778780374801550733605846041829867329766632775 : Int) * 1) * (2553495448066587690263499112832164948802435354651937048510128004329756302708136581148575775043748962357 : Int) = (2555696934289663249208456458302673140767485404162673285189906784704557853441742427190405642373515595132 : Int) * 1 * 2553495448066587690263499112832164948802435354651937048510128004329756302708136581148575775043748962357 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G037082P05LogY ^ 2) * q11EdgeS003G037082P05LogH1)) = N3.frac (2555696934289663249208456458302673140767485404162673285189906784704557853441742427190405642373515595132) (2553495448066587690263499112832164948802435354651937048510128004329756302708136581148575775043748962357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2553495448066587690263499112832164948802435354651937048510128004329756302708136581148575775043748962357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2553495448066587690263499112832164948802435354651937048510128004329756302708136581148575775043748962357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2555696934289663249208456458302673140767485404162673285189906784704557853441742427190405642373515595132 : Int) * 2553495448066587690263499112832164948802435354651937048510128004329756302708136581148575775043748962357 = (2555696934289663249208456458302673140767485404162673285189906784704557853441742427190405642373515595132 : Int) * 2553495448066587690263499112832164948802435354651937048510128004329756302708136581148575775043748962357 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G037082P05LogY ^ 2) * q11EdgeS003G037082P05LogH1)) = q11EdgeS003G037082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P05LogY ^ 2) 0 5 q11EdgeS003G037082P05LogH1 q11EdgeS003G037082P05LogH0 q11EdgeS003G037082P05LogH1_exact hBridge32
theorem q11EdgeS003G037082P05LogP0_exact : (q11EdgeS003G037082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G037082P05LogP0 := by
  have hBridge1 : q11EdgeS003G037082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G037082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G037082P05LogP1_exact : (q11EdgeS003G037082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G037082P05LogP1 := by
  have hBridge1 : q11EdgeS003G037082P05LogP1 = N3.frac (211499267391345025) (81899334105294557569) := rfl
  have hBridge2 : q11EdgeS003G037082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G037082P05LogY = N3.frac (459890495) (9049825087) := rfl
  have hInt4 : (9049825087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9049825087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (81899334105294557569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (459890495 : Int) * (459890495 : Int) * (81899334105294557569 : Int) = (211499267391345025 : Int) * 9049825087 * 9049825087 := rfl
  have hBridge8 : (q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogY) = N3.frac (211499267391345025) (81899334105294557569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P05LogY ^ 2) = (q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogY) := pow_two q11EdgeS003G037082P05LogY
  have hBridge10 : (q11EdgeS003G037082P05LogY ^ 2) = N3.frac (211499267391345025) (81899334105294557569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (81899334105294557569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (81899334105294557569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (211499267391345025 : Int) * (81899334105294557569 : Int) = (211499267391345025 : Int) * 1 * 81899334105294557569 := rfl
  have hBridge15 : (q11EdgeS003G037082P05LogP0 * (q11EdgeS003G037082P05LogY ^ 2)) = N3.frac (211499267391345025) (81899334105294557569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (81899334105294557569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (81899334105294557569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (211499267391345025 : Int) * 81899334105294557569 = (211499267391345025 : Int) * 81899334105294557569 := rfl
  have hBridge19 : (q11EdgeS003G037082P05LogP0 * (q11EdgeS003G037082P05LogY ^ 2)) = q11EdgeS003G037082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P05LogY ^ 2) 0 q11EdgeS003G037082P05LogP0 q11EdgeS003G037082P05LogP1 q11EdgeS003G037082P05LogP0_exact hBridge19
theorem q11EdgeS003G037082P05LogP2_exact : (q11EdgeS003G037082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G037082P05LogP2 := by
  have hBridge1 : q11EdgeS003G037082P05LogP2 = N3.frac (44731940107075661016344278592250625) (6707500926890664288538461945651455189761) := rfl
  have hBridge2 : q11EdgeS003G037082P05LogP1 = N3.frac (211499267391345025) (81899334105294557569) := rfl
  have hBridge3 : q11EdgeS003G037082P05LogY = N3.frac (459890495) (9049825087) := rfl
  have hInt4 : (9049825087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9049825087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (81899334105294557569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (459890495 : Int) * (459890495 : Int) * (81899334105294557569 : Int) = (211499267391345025 : Int) * 9049825087 * 9049825087 := rfl
  have hBridge8 : (q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogY) = N3.frac (211499267391345025) (81899334105294557569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P05LogY ^ 2) = (q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogY) := pow_two q11EdgeS003G037082P05LogY
  have hBridge10 : (q11EdgeS003G037082P05LogY ^ 2) = N3.frac (211499267391345025) (81899334105294557569) := hBridge9.trans hBridge8
  have hInt11 : (81899334105294557569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (81899334105294557569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6707500926890664288538461945651455189761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211499267391345025 : Int) * (211499267391345025 : Int) * (6707500926890664288538461945651455189761 : Int) = (44731940107075661016344278592250625 : Int) * 81899334105294557569 * 81899334105294557569 := rfl
  have hBridge15 : (q11EdgeS003G037082P05LogP1 * (q11EdgeS003G037082P05LogY ^ 2)) = N3.frac (44731940107075661016344278592250625) (6707500926890664288538461945651455189761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6707500926890664288538461945651455189761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6707500926890664288538461945651455189761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44731940107075661016344278592250625 : Int) * 6707500926890664288538461945651455189761 = (44731940107075661016344278592250625 : Int) * 6707500926890664288538461945651455189761 := rfl
  have hBridge19 : (q11EdgeS003G037082P05LogP1 * (q11EdgeS003G037082P05LogY ^ 2)) = q11EdgeS003G037082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P05LogY ^ 2) 1 q11EdgeS003G037082P05LogP1 q11EdgeS003G037082P05LogP2 q11EdgeS003G037082P05LogP1_exact hBridge19
theorem q11EdgeS003G037082P05LogP3_exact : (q11EdgeS003G037082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G037082P05LogP3 := by
  have hBridge1 : q11EdgeS003G037082P05LogP3 = N3.frac (9460772561640026037999317179237576182083160646890625) (549339859422991438539493777831363884379382416860913433851009) := rfl
  have hBridge2 : q11EdgeS003G037082P05LogP2 = N3.frac (44731940107075661016344278592250625) (6707500926890664288538461945651455189761) := rfl
  have hBridge3 : q11EdgeS003G037082P05LogY = N3.frac (459890495) (9049825087) := rfl
  have hInt4 : (9049825087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9049825087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (81899334105294557569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (459890495 : Int) * (459890495 : Int) * (81899334105294557569 : Int) = (211499267391345025 : Int) * 9049825087 * 9049825087 := rfl
  have hBridge8 : (q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogY) = N3.frac (211499267391345025) (81899334105294557569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P05LogY ^ 2) = (q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogY) := pow_two q11EdgeS003G037082P05LogY
  have hBridge10 : (q11EdgeS003G037082P05LogY ^ 2) = N3.frac (211499267391345025) (81899334105294557569) := hBridge9.trans hBridge8
  have hInt11 : (6707500926890664288538461945651455189761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (81899334105294557569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (549339859422991438539493777831363884379382416860913433851009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44731940107075661016344278592250625 : Int) * (211499267391345025 : Int) * (549339859422991438539493777831363884379382416860913433851009 : Int) = (9460772561640026037999317179237576182083160646890625 : Int) * 6707500926890664288538461945651455189761 * 81899334105294557569 := rfl
  have hBridge15 : (q11EdgeS003G037082P05LogP2 * (q11EdgeS003G037082P05LogY ^ 2)) = N3.frac (9460772561640026037999317179237576182083160646890625) (549339859422991438539493777831363884379382416860913433851009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (549339859422991438539493777831363884379382416860913433851009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (549339859422991438539493777831363884379382416860913433851009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9460772561640026037999317179237576182083160646890625 : Int) * 549339859422991438539493777831363884379382416860913433851009 = (9460772561640026037999317179237576182083160646890625 : Int) * 549339859422991438539493777831363884379382416860913433851009 := rfl
  have hBridge19 : (q11EdgeS003G037082P05LogP2 * (q11EdgeS003G037082P05LogY ^ 2)) = q11EdgeS003G037082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P05LogY ^ 2) 2 q11EdgeS003G037082P05LogP2 q11EdgeS003G037082P05LogP3 q11EdgeS003G037082P05LogP2_exact hBridge19
theorem q11EdgeS003G037082P05LogP4_exact : (q11EdgeS003G037082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G037082P05LogP4 := by
  have hBridge1 : q11EdgeS003G037082P05LogP4 = N3.frac (2000946465743004099552099760750748712858905741777352072108302812890625) (44990568684239120557047012249023519312306263769791522592878498154556540519237121) := rfl
  have hBridge2 : q11EdgeS003G037082P05LogP3 = N3.frac (9460772561640026037999317179237576182083160646890625) (549339859422991438539493777831363884379382416860913433851009) := rfl
  have hBridge3 : q11EdgeS003G037082P05LogY = N3.frac (459890495) (9049825087) := rfl
  have hInt4 : (9049825087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9049825087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (81899334105294557569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (459890495 : Int) * (459890495 : Int) * (81899334105294557569 : Int) = (211499267391345025 : Int) * 9049825087 * 9049825087 := rfl
  have hBridge8 : (q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogY) = N3.frac (211499267391345025) (81899334105294557569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P05LogY ^ 2) = (q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogY) := pow_two q11EdgeS003G037082P05LogY
  have hBridge10 : (q11EdgeS003G037082P05LogY ^ 2) = N3.frac (211499267391345025) (81899334105294557569) := hBridge9.trans hBridge8
  have hInt11 : (549339859422991438539493777831363884379382416860913433851009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (81899334105294557569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44990568684239120557047012249023519312306263769791522592878498154556540519237121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9460772561640026037999317179237576182083160646890625 : Int) * (211499267391345025 : Int) * (44990568684239120557047012249023519312306263769791522592878498154556540519237121 : Int) = (2000946465743004099552099760750748712858905741777352072108302812890625 : Int) * 549339859422991438539493777831363884379382416860913433851009 * 81899334105294557569 := rfl
  have hBridge15 : (q11EdgeS003G037082P05LogP3 * (q11EdgeS003G037082P05LogY ^ 2)) = N3.frac (2000946465743004099552099760750748712858905741777352072108302812890625) (44990568684239120557047012249023519312306263769791522592878498154556540519237121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44990568684239120557047012249023519312306263769791522592878498154556540519237121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44990568684239120557047012249023519312306263769791522592878498154556540519237121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2000946465743004099552099760750748712858905741777352072108302812890625 : Int) * 44990568684239120557047012249023519312306263769791522592878498154556540519237121 = (2000946465743004099552099760750748712858905741777352072108302812890625 : Int) * 44990568684239120557047012249023519312306263769791522592878498154556540519237121 := rfl
  have hBridge19 : (q11EdgeS003G037082P05LogP3 * (q11EdgeS003G037082P05LogY ^ 2)) = q11EdgeS003G037082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P05LogY ^ 2) 3 q11EdgeS003G037082P05LogP3 q11EdgeS003G037082P05LogP4 q11EdgeS003G037082P05LogP3_exact hBridge19
theorem q11EdgeS003G037082P05LogP5_exact : (q11EdgeS003G037082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G037082P05LogP5 := by
  have hBridge1 : q11EdgeS003G037082P05LogP5 = N3.frac (423198711593946422093121710623977692144347812610487529440338580633430905690126962890625) (3684697616257702294752523972340786361908276125038870199870314580562418907226748313345708189096318849) := rfl
  have hBridge2 : q11EdgeS003G037082P05LogP4 = N3.frac (2000946465743004099552099760750748712858905741777352072108302812890625) (44990568684239120557047012249023519312306263769791522592878498154556540519237121) := rfl
  have hBridge3 : q11EdgeS003G037082P05LogY = N3.frac (459890495) (9049825087) := rfl
  have hInt4 : (9049825087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9049825087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (81899334105294557569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (459890495 : Int) * (459890495 : Int) * (81899334105294557569 : Int) = (211499267391345025 : Int) * 9049825087 * 9049825087 := rfl
  have hBridge8 : (q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogY) = N3.frac (211499267391345025) (81899334105294557569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P05LogY ^ 2) = (q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogY) := pow_two q11EdgeS003G037082P05LogY
  have hBridge10 : (q11EdgeS003G037082P05LogY ^ 2) = N3.frac (211499267391345025) (81899334105294557569) := hBridge9.trans hBridge8
  have hInt11 : (44990568684239120557047012249023519312306263769791522592878498154556540519237121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (81899334105294557569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3684697616257702294752523972340786361908276125038870199870314580562418907226748313345708189096318849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2000946465743004099552099760750748712858905741777352072108302812890625 : Int) * (211499267391345025 : Int) * (3684697616257702294752523972340786361908276125038870199870314580562418907226748313345708189096318849 : Int) = (423198711593946422093121710623977692144347812610487529440338580633430905690126962890625 : Int) * 44990568684239120557047012249023519312306263769791522592878498154556540519237121 * 81899334105294557569 := rfl
  have hBridge15 : (q11EdgeS003G037082P05LogP4 * (q11EdgeS003G037082P05LogY ^ 2)) = N3.frac (423198711593946422093121710623977692144347812610487529440338580633430905690126962890625) (3684697616257702294752523972340786361908276125038870199870314580562418907226748313345708189096318849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3684697616257702294752523972340786361908276125038870199870314580562418907226748313345708189096318849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3684697616257702294752523972340786361908276125038870199870314580562418907226748313345708189096318849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (423198711593946422093121710623977692144347812610487529440338580633430905690126962890625 : Int) * 3684697616257702294752523972340786361908276125038870199870314580562418907226748313345708189096318849 = (423198711593946422093121710623977692144347812610487529440338580633430905690126962890625 : Int) * 3684697616257702294752523972340786361908276125038870199870314580562418907226748313345708189096318849 := rfl
  have hBridge19 : (q11EdgeS003G037082P05LogP4 * (q11EdgeS003G037082P05LogY ^ 2)) = q11EdgeS003G037082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P05LogY ^ 2) 4 q11EdgeS003G037082P05LogP4 q11EdgeS003G037082P05LogP5 q11EdgeS003G037082P05LogP4_exact hBridge19
theorem q11EdgeS003G037082P05LogP6_exact : (q11EdgeS003G037082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G037082P05LogP6 := by
  have hBridge1 : q11EdgeS003G037082P05LogP6 = N3.frac (89506217463080780278668599941450662685064536091843567324019087506808570095062515411378767217480712890625) (301774281150871995589907112768227866090260276999465242627279211141514828868048179873517732861587897500623649132010318081) := rfl
  have hBridge2 : q11EdgeS003G037082P05LogP5 = N3.frac (423198711593946422093121710623977692144347812610487529440338580633430905690126962890625) (3684697616257702294752523972340786361908276125038870199870314580562418907226748313345708189096318849) := rfl
  have hBridge3 : q11EdgeS003G037082P05LogY = N3.frac (459890495) (9049825087) := rfl
  have hInt4 : (9049825087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9049825087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (81899334105294557569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (459890495 : Int) * (459890495 : Int) * (81899334105294557569 : Int) = (211499267391345025 : Int) * 9049825087 * 9049825087 := rfl
  have hBridge8 : (q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogY) = N3.frac (211499267391345025) (81899334105294557569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P05LogY ^ 2) = (q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogY) := pow_two q11EdgeS003G037082P05LogY
  have hBridge10 : (q11EdgeS003G037082P05LogY ^ 2) = N3.frac (211499267391345025) (81899334105294557569) := hBridge9.trans hBridge8
  have hInt11 : (3684697616257702294752523972340786361908276125038870199870314580562418907226748313345708189096318849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (81899334105294557569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (301774281150871995589907112768227866090260276999465242627279211141514828868048179873517732861587897500623649132010318081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (423198711593946422093121710623977692144347812610487529440338580633430905690126962890625 : Int) * (211499267391345025 : Int) * (301774281150871995589907112768227866090260276999465242627279211141514828868048179873517732861587897500623649132010318081 : Int) = (89506217463080780278668599941450662685064536091843567324019087506808570095062515411378767217480712890625 : Int) * 3684697616257702294752523972340786361908276125038870199870314580562418907226748313345708189096318849 * 81899334105294557569 := rfl
  have hBridge15 : (q11EdgeS003G037082P05LogP5 * (q11EdgeS003G037082P05LogY ^ 2)) = N3.frac (89506217463080780278668599941450662685064536091843567324019087506808570095062515411378767217480712890625) (301774281150871995589907112768227866090260276999465242627279211141514828868048179873517732861587897500623649132010318081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (301774281150871995589907112768227866090260276999465242627279211141514828868048179873517732861587897500623649132010318081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (301774281150871995589907112768227866090260276999465242627279211141514828868048179873517732861587897500623649132010318081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89506217463080780278668599941450662685064536091843567324019087506808570095062515411378767217480712890625 : Int) * 301774281150871995589907112768227866090260276999465242627279211141514828868048179873517732861587897500623649132010318081 = (89506217463080780278668599941450662685064536091843567324019087506808570095062515411378767217480712890625 : Int) * 301774281150871995589907112768227866090260276999465242627279211141514828868048179873517732861587897500623649132010318081 := rfl
  have hBridge19 : (q11EdgeS003G037082P05LogP5 * (q11EdgeS003G037082P05LogY ^ 2)) = q11EdgeS003G037082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P05LogY ^ 2) 5 q11EdgeS003G037082P05LogP5 q11EdgeS003G037082P05LogP6 q11EdgeS003G037082P05LogP5_exact hBridge19
def q11EdgeS003G037082P05LogPositive : QI := ⟨((873968838227 : Rat) / 1099511627776), ((873968838229 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G037082P05LogPositive_exact : logPos q11EdgeS003G037082P05LogArgument q11EdgeS003G037082P05LogK = q11EdgeS003G037082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G037082P05LogArgument q11EdgeS003G037082P05LogK q11EdgeS003G037082P05LogDown q11EdgeS003G037082P05LogUp q11EdgeS003G037082P05LogY q11EdgeS003G037082P05LogH0 q11EdgeS003G037082P05LogP6 q11EdgeS003G037082P05LogPositive
    q11EdgeS003G037082P05LogDown_exact q11EdgeS003G037082P05LogUp_exact q11EdgeS003G037082P05LogY_exact q11EdgeS003G037082P05LogH0_exact q11EdgeS003G037082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P05LogDown = N3.frac (4754857791) (4294967296) := rfl
  have hBridge5 : q11EdgeS003G037082P05LogUp = N3.frac (1217243594497) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G037082P05LogY = N3.frac (459890495) (9049825087) := rfl
  have hBridge7 : q11EdgeS003G037082P05LogH0 = N3.frac (2555696934289663249208456458302673140767485404162673285189906784704557853441742427190405642373515595132) (2553495448066587690263499112832164948802435354651937048510128004329756302708136581148575775043748962357) := rfl
  have hBridge8 : q11EdgeS003G037082P05LogP6 = N3.frac (89506217463080780278668599941450662685064536091843567324019087506808570095062515411378767217480712890625) (301774281150871995589907112768227866090260276999465242627279211141514828868048179873517732861587897500623649132010318081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (4294967296 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4294967295 rfl
  have hInt11 : (0 : Int) * 4294967296 < (4754857791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4754857790 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G037082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (9049825087 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9049825086 rfl
  have hInt15 : (0 : Int) * 9049825087 ≤ (459890495 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 459890495 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G037082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (9049825087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2553495448066587690263499112832164948802435354651937048510128004329756302708136581148575775043748962357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (23108687165453310925831999911710769974194350079224842054751692387164673208844460471100792323311387882068597250059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (459890495 : Int) * (2555696934289663249208456458302673140767485404162673285189906784704557853441742427190405642373515595132 : Int) * (23108687165453310925831999911710769974194350079224842054751692387164673208844460471100792323311387882068597250059 : Int) = (1175340728180455705061785398794763210530763542425646877649262400221637539975460378503097110121949061935475070340 : Int) * 9049825087 * 2553495448066587690263499112832164948802435354651937048510128004329756302708136581148575775043748962357 := rfl
  have hBridge21 : (q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogH0) = N3.frac (1175340728180455705061785398794763210530763542425646877649262400221637539975460378503097110121949061935475070340) (23108687165453310925831999911710769974194350079224842054751692387164673208844460471100792323311387882068597250059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (23108687165453310925831999911710769974194350079224842054751692387164673208844460471100792323311387882068597250059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (23108687165453310925831999911710769974194350079224842054751692387164673208844460471100792323311387882068597250059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1175340728180455705061785398794763210530763542425646877649262400221637539975460378503097110121949061935475070340 : Int) * (23108687165453310925831999911710769974194350079224842054751692387164673208844460471100792323311387882068597250059 : Int) = (2350681456360911410123570797589526421061527084851293755298524800443275079950920757006194220243898123870950140680 : Int) * 1 * 23108687165453310925831999911710769974194350079224842054751692387164673208844460471100792323311387882068597250059 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogH0)) = N3.frac (2350681456360911410123570797589526421061527084851293755298524800443275079950920757006194220243898123870950140680) (23108687165453310925831999911710769974194350079224842054751692387164673208844460471100792323311387882068597250059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (9049825087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (301774281150871995589907112768227866090260276999465242627279211141514828868048179873517732861587897500623649132010318081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2731004460170552617615294753129646559076114061149329638312893195542050805472574230944049265790162453456728498060352751312283498047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (459890495 : Int) * (89506217463080780278668599941450662685064536091843567324019087506808570095062515411378767217480712890625 : Int) * (2731004460170552617615294753129646559076114061149329638312893195542050805472574230944049265790162453456728498060352751312283498047 : Int) = (41163058654673864267343140368030716280312358610223303639208963542954509171260497268484109888136977704222412109375 : Int) * 9049825087 * 301774281150871995589907112768227866090260276999465242627279211141514828868048179873517732861587897500623649132010318081 := rfl
  have hBridge31 : (q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogP6) = N3.frac (41163058654673864267343140368030716280312358610223303639208963542954509171260497268484109888136977704222412109375) (2731004460170552617615294753129646559076114061149329638312893195542050805472574230944049265790162453456728498060352751312283498047) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (9049825087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (9049825087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (81899334105294557569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (459890495 : Int) * (459890495 : Int) * (81899334105294557569 : Int) = (211499267391345025 : Int) * 9049825087 * 9049825087 := rfl
  have hBridge36 : (q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogY) = N3.frac (211499267391345025) (81899334105294557569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G037082P05LogY ^ 2) = (q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogY) := pow_two q11EdgeS003G037082P05LogY
  have hBridge38 : (q11EdgeS003G037082P05LogY ^ 2) = N3.frac (211499267391345025) (81899334105294557569) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (81899334105294557569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (81899334105294557569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 81899334105294557569 - (211499267391345025 : Int) * 1) * (81899334105294557569 : Int) = (81687834837903212544 : Int) * 1 * 81899334105294557569 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G037082P05LogY ^ 2)) = N3.frac (81687834837903212544) (81899334105294557569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (2731004460170552617615294753129646559076114061149329638312893195542050805472574230944049265790162453456728498060352751312283498047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (81899334105294557569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2723951833322256581915412986250752778820996942786244813912628037387025320598097448804539369882984911033790122972908990202193641472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (81687834837903212544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (41163058654673864267343140368030716280312358610223303639208963542954509171260497268484109888136977704222412109375 : Int) * 81899334105294557569 * (2723951833322256581915412986250752778820996942786244813912628037387025320598097448804539369882984911033790122972908990202193641472 : Int) = (41163058654673864267343140368030716280312358610223303639208963542954509171260497268484109888136977704222412109375 : Int) * 2731004460170552617615294753129646559076114061149329638312893195542050805472574230944049265790162453456728498060352751312283498047 * (81687834837903212544 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogP6) / ((1 : Rat) - (q11EdgeS003G037082P05LogY ^ 2))) = N3.frac (41163058654673864267343140368030716280312358610223303639208963542954509171260497268484109888136977704222412109375) (2723951833322256581915412986250752778820996942786244813912628037387025320598097448804539369882984911033790122972908990202193641472) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2723951833322256581915412986250752778820996942786244813912628037387025320598097448804539369882984911033790122972908990202193641472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1361975916661128290957706493125376389410498471393122406956314018693512660299048724402269684941492455516895061486454495101096820736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (41163058654673864267343140368030716280312358610223303639208963542954509171260497268484109888136977704222412109375 : Int) * (1361975916661128290957706493125376389410498471393122406956314018693512660299048724402269684941492455516895061486454495101096820736 : Int) = (41163058654673864267343140368030716280312358610223303639208963542954509171260497268484109888136977704222412109375 : Int) * 1 * 2723951833322256581915412986250752778820996942786244813912628037387025320598097448804539369882984911033790122972908990202193641472 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogP6) / ((1 : Rat) - (q11EdgeS003G037082P05LogY ^ 2)))) = N3.frac (41163058654673864267343140368030716280312358610223303639208963542954509171260497268484109888136977704222412109375) (1361975916661128290957706493125376389410498471393122406956314018693512660299048724402269684941492455516895061486454495101096820736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G037082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G037082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G037082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G037082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1217243594497 : Int) * 4294967296 - (4754857791 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 4294967296 := rfl
  have hBridge70 : (q11EdgeS003G037082P05LogUp - q11EdgeS003G037082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1217243594496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4754857791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 4294967296 * (1217243594496 : Int) = (1 : Int) * 1099511627776 * (4754857791 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G037082P05LogUp - q11EdgeS003G037082P05LogDown) / q11EdgeS003G037082P05LogDown) = N3.frac (1) (1217243594496) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (23108687165453310925831999911710769974194350079224842054751692387164673208844460471100792323311387882068597250059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1361975916661128290957706493125376389410498471393122406956314018693512660299048724402269684941492455516895061486454495101096820736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (314616436748720635211230199911961945953825146891811276006908538318201424529080255336924297221484757224402759203370988368353365590016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2350681456360911410123570797589526421061527084851293755298524800443275079950920757006194220243898123870950140680 : Int) * 1361975916661128290957706493125376389410498471393122406956314018693512660299048724402269684941492455516895061486454495101096820736 - (41163058654673864267343140368030716280312358610223303639208963542954509171260497268484109888136977704222412109375 : Int) * 23108687165453310925831999911710769974194350079224842054751692387164673208844460471100792323311387882068597250059) * (314616436748720635211230199911961945953825146891811276006908538318201424529080255336924297221484757224402759203370988368353365590016 : Int) = (32003679760621977043216181578848342533597356309714000255749965775545714873203462857016927869042718031045437460202827470192926182695 : Int) * 23108687165453310925831999911710769974194350079224842054751692387164673208844460471100792323311387882068597250059 * 1361975916661128290957706493125376389410498471393122406956314018693512660299048724402269684941492455516895061486454495101096820736 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogP6) / ((1 : Rat) - (q11EdgeS003G037082P05LogY ^ 2))))) = N3.frac (32003679760621977043216181578848342533597356309714000255749965775545714873203462857016927869042718031045437460202827470192926182695) (314616436748720635211230199911961945953825146891811276006908538318201424529080255336924297221484757224402759203370988368353365590016) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G037082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (314616436748720635211230199911961945953825146891811276006908538318201424529080255336924297221484757224402759203370988368353365590016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (150020807623253171544661617237072918869888852544694555285887021216488563789882781666242741213552836048318271257100576576401408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((32003679760621977043216181578848342533597356309714000255749965775545714873203462857016927869042718031045437460202827470192926182695 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 314616436748720635211230199911961945953825146891811276006908538318201424529080255336924297221484757224402759203370988368353365590016) * (150020807623253171544661617237072918869888852544694555285887021216488563789882781666242741213552836048318271257100576576401408000000000000000000000 : Int) = (119247043538481737122833959837391897717343313730956461135478506277078134858952888154197679257705761960465618586733724430413234375134639654624381011 : Int) * 314616436748720635211230199911961945953825146891811276006908538318201424529080255336924297221484757224402759203370988368353365590016 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogP6) / ((1 : Rat) - (q11EdgeS003G037082P05LogY ^ 2))))) + ((q11EdgeS003G037082P05LogK : Rat) * L2.lo)) = N3.frac (119247043538481737122833959837391897717343313730956461135478506277078134858952888154197679257705761960465618586733724430413234375134639654624381011) (150020807623253171544661617237072918869888852544694555285887021216488563789882781666242741213552836048318271257100576576401408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (23108687165453310925831999911710769974194350079224842054751692387164673208844460471100792323311387882068597250059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1361975916661128290957706493125376389410498471393122406956314018693512660299048724402269684941492455516895061486454495101096820736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (314616436748720635211230199911961945953825146891811276006908538318201424529080255336924297221484757224402759203370988368353365590016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2350681456360911410123570797589526421061527084851293755298524800443275079950920757006194220243898123870950140680 : Int) * 1361975916661128290957706493125376389410498471393122406956314018693512660299048724402269684941492455516895061486454495101096820736 + (41163058654673864267343140368030716280312358610223303639208963542954509171260497268484109888136977704222412109375 : Int) * 23108687165453310925831999911710769974194350079224842054751692387164673208844460471100792323311387882068597250059) * (314616436748720635211230199911961945953825146891811276006908538318201424529080255336924297221484757224402759203370988368353365590016 : Int) = (32003679760621996060549280038173634046128206339904921760059643698711996187744619702000164991392456070704205779486526820947320713945 : Int) * 23108687165453310925831999911710769974194350079224842054751692387164673208844460471100792323311387882068597250059 * 1361975916661128290957706493125376389410498471393122406956314018693512660299048724402269684941492455516895061486454495101096820736 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogP6) / ((1 : Rat) - (q11EdgeS003G037082P05LogY ^ 2))))) = N3.frac (32003679760621996060549280038173634046128206339904921760059643698711996187744619702000164991392456070704205779486526820947320713945) (314616436748720635211230199911961945953825146891811276006908538318201424529080255336924297221484757224402759203370988368353365590016) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (314616436748720635211230199911961945953825146891811276006908538318201424529080255336924297221484757224402759203370988368353365590016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1217243594496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (314616436748720635211230199911961945953825146891811276006908538318201424529080255336924297221484757224402759203370988368353365590016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((32003679760621996060549280038173634046128206339904921760059643698711996187744619702000164991392456070704205779486526820947320713945 : Int) * 1217243594496 + (1 : Int) * 314616436748720635211230199911961945953825146891811276006908538318201424529080255336924297221484757224402759203370988368353365590016) * (314616436748720635211230199911961945953825146891811276006908538318201424529080255336924297221484757224402759203370988368353365590016 : Int) = (32003679760880462351250105328385529674282041351493837118232158557190964834107964601996296073877202571090430439324691742868151284441 : Int) * 314616436748720635211230199911961945953825146891811276006908538318201424529080255336924297221484757224402759203370988368353365590016 * 1217243594496 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogP6) / ((1 : Rat) - (q11EdgeS003G037082P05LogY ^ 2))))) + ((q11EdgeS003G037082P05LogUp - q11EdgeS003G037082P05LogDown) / q11EdgeS003G037082P05LogDown)) = N3.frac (32003679760880462351250105328385529674282041351493837118232158557190964834107964601996296073877202571090430439324691742868151284441) (314616436748720635211230199911961945953825146891811276006908538318201424529080255336924297221484757224402759203370988368353365590016) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G037082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (314616436748720635211230199911961945953825146891811276006908538318201424529080255336924297221484757224402759203370988368353365590016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (150020807623253171544661617237072918869888852544694555285887021216488563789882781666242741213552836048318271257100576576401408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((32003679760880462351250105328385529674282041351493837118232158557190964834107964601996296073877202571090430439324691742868151284441 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 314616436748720635211230199911961945953825146891811276006908538318201424529080255336924297221484757224402759203370988368353365590016) * (150020807623253171544661617237072918869888852544694555285887021216488563789882781666242741213552836048318271257100576576401408000000000000000000000 : Int) = (119247043538604992522704136241527557781990947875592519374669570123922360378567780295204897441873416377208857644438339560789872721305718807860938669 : Int) * 314616436748720635211230199911961945953825146891811276006908538318201424529080255336924297221484757224402759203370988368353365590016 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogP6) / ((1 : Rat) - (q11EdgeS003G037082P05LogY ^ 2))))) + ((q11EdgeS003G037082P05LogUp - q11EdgeS003G037082P05LogDown) / q11EdgeS003G037082P05LogDown)) + ((q11EdgeS003G037082P05LogK : Rat) * L2.hi)) = N3.frac (119247043538604992522704136241527557781990947875592519374669570123922360378567780295204897441873416377208857644438339560789872721305718807860938669) (150020807623253171544661617237072918869888852544694555285887021216488563789882781666242741213552836048318271257100576576401408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (150020807623253171544661617237072918869888852544694555285887021216488563789882781666242741213552836048318271257100576576401408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (873968838227 : Int) * 150020807623253171544661617237072918869888852544694555285887021216488563789882781666242741213552836048318271257100576576401408000000000000000000000 ≤ (119247043538481737122833959837391897717343313730956461135478506277078134858952888154197679257705761960465618586733724430413234375134639654624381011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100758234394245378458997190829259395448977228675351919619003384029703391961094605341029496176208083477120252589286113970262249819251611261034561536 rfl
  have hInt114 : (119247043538481737122833959837391897717343313730956461135478506277078134858952888154197679257705761960465618586733724430413234375134639654624381011 : Int) * 1099511627776 < ((873968838227 : Int)+1) * 150020807623253171544661617237072918869888852544694555285887021216488563789882781666242741213552836048318271257100576576401408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49262573229007793085664426407813523420911623869342635666883637186785171828788176325213245037344752571198018667814462606139158180748388738965438463 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogP6) / ((1 : Rat) - (q11EdgeS003G037082P05LogY ^ 2))))) + ((q11EdgeS003G037082P05LogK : Rat) * L2.lo))) = N3.frac (873968838227) 1099511627776 := root129_rdn_cert (873968838227 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (150020807623253171544661617237072918869888852544694555285887021216488563789882781666242741213552836048318271257100576576401408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((873968838229 : Int)-1) * 150020807623253171544661617237072918869888852544694555285887021216488563789882781666242741213552836048318271257100576576401408000000000000000000000 < (119247043538604992522704136241527557781990947875592519374669570123922360378567780295204897441873416377208857644438339560789872721305718807860938669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86258172114431644101801589601104086815198189807960332049955124591024302780728009514551414403849892408303757520201629355284658568918860599492870143 rfl
  have hInt118 : (119247043538604992522704136241527557781990947875592519374669570123922360378567780295204897441873416377208857644438339560789872721305718807860938669 : Int) * 1099511627776 ≤ (873968838229 : Int) * 150020807623253171544661617237072918869888852544694555285887021216488563789882781666242741213552836048318271257100576576401408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63762635508821527442860027635968832054690662736734223235931896625464261009154772151691326809702943640014513736898947221116749431081139400507129856 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogP6) / ((1 : Rat) - (q11EdgeS003G037082P05LogY ^ 2))))) + ((q11EdgeS003G037082P05LogUp - q11EdgeS003G037082P05LogDown) / q11EdgeS003G037082P05LogDown)) + ((q11EdgeS003G037082P05LogK : Rat) * L2.hi))) = N3.frac (873968838229) 1099511627776 := root129_rup_cert (873968838229 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G037082P05LogPositive.lo = N3.frac (873968838227) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G037082P05LogPositive.hi = N3.frac (873968838229) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (873968838227 : Int) * 1099511627776 = (873968838227 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogP6) / ((1 : Rat) - (q11EdgeS003G037082P05LogY ^ 2))))) + ((q11EdgeS003G037082P05LogK : Rat) * L2.lo))) = q11EdgeS003G037082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (873968838229 : Int) * 1099511627776 = (873968838229 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G037082P05LogY * q11EdgeS003G037082P05LogP6) / ((1 : Rat) - (q11EdgeS003G037082P05LogY ^ 2))))) + ((q11EdgeS003G037082P05LogUp - q11EdgeS003G037082P05LogDown) / q11EdgeS003G037082P05LogDown)) + ((q11EdgeS003G037082P05LogK : Rat) * L2.hi))) = q11EdgeS003G037082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G037082P05LogValue : QI := ⟨((873968838227 : Rat) / 1099511627776), ((873968838229 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G037082P05LogValue_exact : logI q11EdgeS003G037082P05LogArgument = q11EdgeS003G037082P05LogValue := by
  refine q11LogI082_exact q11EdgeS003G037082P05LogArgument q11EdgeS003G037082P05LogK q11EdgeS003G037082P05LogPositive q11EdgeS003G037082P05LogValue q11EdgeS003G037082P05LogK_exact q11EdgeS003G037082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P05LogArgument = N3.frac (15398785562949169108174140228093950477168969) (6954706460003387571656922330671250006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6954706460003387571656922330671250006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6954706460003387571656922330671250006249999 rfl
  have hInt7 : (0 : Int) * 6954706460003387571656922330671250006250000 < (15398785562949169108174140228093950477168969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15398785562949169108174140228093950477168968 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G037082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G037082P05LogPositive.lo = N3.frac (873968838227) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G037082P05LogPositive.hi = N3.frac (873968838229) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G037082P05LogValue.lo = N3.frac (873968838227) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G037082P05LogValue.hi = N3.frac (873968838229) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (873968838227 : Int) * 1099511627776 = (873968838227 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G037082P05LogPositive.lo = q11EdgeS003G037082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (873968838229 : Int) * 1099511627776 = (873968838229 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G037082P05LogPositive.hi = q11EdgeS003G037082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G037082P05AtanMagnitude : Rat := ((3687865375577180758813 : Rat) / 1341057245075000000000)
def q11EdgeS003G037082P05AtanReduced : Rat := ((1341057245075000000000 : Rat) / 3687865375577180758813)
def q11EdgeS003G037082P05AtanRatio : Rat := ((1676363604722819241187 : Rat) / 16092518747383723035252)
def q11EdgeS003G037082P05AtanDown : Rat := ((57268265605 : Rat) / 549755813888)
def q11EdgeS003G037082P05AtanUp : Rat := ((114536531211 : Rat) / 1099511627776)
def q11EdgeS003G037082P05AtanIndex : Nat := 1
theorem q11EdgeS003G037082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G037082P05AtanArgument = q11EdgeS003G037082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS003G037082P05AtanArgument = N3.frac (3687865375577180758813) (1341057245075000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1341057245075000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1341057245074999999999 rfl
  have hInt5 : (0 : Int) * 1341057245075000000000 ≤ (3687865375577180758813 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3687865375577180758813 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G037082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G037082P05AtanMagnitude = N3.frac (3687865375577180758813) (1341057245075000000000) := rfl
  have hInt8 : (1341057245075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1341057245075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3687865375577180758813 : Int) * 1341057245075000000000 = (3687865375577180758813 : Int) * 1341057245075000000000 := rfl
  have hBridge11 : q11EdgeS003G037082P05AtanArgument = q11EdgeS003G037082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G037082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS003G037082P05AtanMagnitude = q11EdgeS003G037082P05AtanReduced := by
  have hBridge1 : q11EdgeS003G037082P05AtanMagnitude = N3.frac (3687865375577180758813) (1341057245075000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1341057245075000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1341057245074999999999 rfl
  have hInt5 : (1 : Int) * 1341057245075000000000 < (3687865375577180758813 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2346808130502180758812 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G037082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1341057245075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3687865375577180758813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3687865375577180758813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1341057245075000000000 * (3687865375577180758813 : Int) = (1341057245075000000000 : Int) * 1 * (3687865375577180758813 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G037082P05AtanMagnitude) = N3.frac (1341057245075000000000) (3687865375577180758813) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G037082P05AtanReduced = N3.frac (1341057245075000000000) (3687865375577180758813) := rfl
  have hInt14 : (3687865375577180758813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3687865375577180758813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1341057245075000000000 : Int) * 3687865375577180758813 = (1341057245075000000000 : Int) * 3687865375577180758813 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G037082P05AtanMagnitude) = q11EdgeS003G037082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G037082P05AtanIndex_exact : atIdx q11EdgeS003G037082P05AtanReduced = q11EdgeS003G037082P05AtanIndex := by
  have hBridge1 : q11EdgeS003G037082P05AtanReduced = N3.frac (1341057245075000000000) (3687865375577180758813) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3687865375577180758813 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3687865375577180758812 rfl
  have hInt12 : (1 : Int) * 3687865375577180758813 ≤ (1341057245075000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7040592585022819241187 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G037082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3687865375577180758813 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3687865375577180758812 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1341057245075000000000 : Int) * 8 < (3 : Int) * 3687865375577180758813 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 335138166131542276438 rfl
  have hBridge25 : q11EdgeS003G037082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G037082P05AtanIndex]
theorem q11EdgeS003G037082P05AtanRatio_exact : (q11EdgeS003G037082P05AtanReduced - (q11EdgeS003G037082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS003G037082P05AtanReduced * ((q11EdgeS003G037082P05AtanIndex : Rat) / 4)) = q11EdgeS003G037082P05AtanRatio := by
  have hBridge1 : q11EdgeS003G037082P05AtanReduced = N3.frac (1341057245075000000000) (3687865375577180758813) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G037082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G037082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G037082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G037082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3687865375577180758813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14751461502308723035252 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1341057245075000000000 : Int) * 4 - (1 : Int) * 3687865375577180758813) * (14751461502308723035252 : Int) = (1676363604722819241187 : Int) * 3687865375577180758813 * 4 := rfl
  have hBridge16 : (q11EdgeS003G037082P05AtanReduced - ((q11EdgeS003G037082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (1676363604722819241187) (14751461502308723035252) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3687865375577180758813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3687865375577180758813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1341057245075000000000 : Int) * (1 : Int) * (3687865375577180758813 : Int) = (335264311268750000000 : Int) * 3687865375577180758813 * 4 := rfl
  have hBridge22 : (q11EdgeS003G037082P05AtanReduced * ((q11EdgeS003G037082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (335264311268750000000) (3687865375577180758813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3687865375577180758813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3687865375577180758813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3687865375577180758813 + (335264311268750000000 : Int) * 1) * (3687865375577180758813 : Int) = (4023129686845930758813 : Int) * 1 * 3687865375577180758813 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G037082P05AtanReduced * ((q11EdgeS003G037082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (4023129686845930758813) (3687865375577180758813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14751461502308723035252 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3687865375577180758813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16092518747383723035252 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4023129686845930758813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1676363604722819241187 : Int) * 3687865375577180758813 * (16092518747383723035252 : Int) = (1676363604722819241187 : Int) * 14751461502308723035252 * (4023129686845930758813 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G037082P05AtanReduced - ((q11EdgeS003G037082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G037082P05AtanReduced * ((q11EdgeS003G037082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1676363604722819241187) (16092518747383723035252) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G037082P05AtanRatio = N3.frac (1676363604722819241187) (16092518747383723035252) := rfl
  have hInt35 : (16092518747383723035252 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (16092518747383723035252 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1676363604722819241187 : Int) * 16092518747383723035252 = (1676363604722819241187 : Int) * 16092518747383723035252 := rfl
  have hBridge38 : ((q11EdgeS003G037082P05AtanReduced - ((q11EdgeS003G037082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G037082P05AtanReduced * ((q11EdgeS003G037082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G037082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G037082P05AtanDown_exact : rdn q11EdgeS003G037082P05AtanRatio = q11EdgeS003G037082P05AtanDown := by
  have hBridge1 : q11EdgeS003G037082P05AtanRatio = N3.frac (1676363604722819241187) (16092518747383723035252) := rfl
  have hInt2 : 0 < (16092518747383723035252 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (114536531210 : Int) * 16092518747383723035252 ≤ (1676363604722819241187 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16004125896194884195192 rfl
  have hInt4 : (1676363604722819241187 : Int) * 1099511627776 < ((114536531210 : Int)+1) * 16092518747383723035252 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88392851188838840059 rfl
  have hBridge5 : (rdn q11EdgeS003G037082P05AtanRatio) = N3.frac (114536531210) 1099511627776 := root129_rdn_cert (114536531210 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G037082P05AtanDown = N3.frac (57268265605) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (114536531210 : Int) * 549755813888 = (57268265605 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G037082P05AtanRatio) = q11EdgeS003G037082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G037082P05AtanUp_exact : rup q11EdgeS003G037082P05AtanRatio = q11EdgeS003G037082P05AtanUp := by
  have hBridge1 : q11EdgeS003G037082P05AtanRatio = N3.frac (1676363604722819241187) (16092518747383723035252) := rfl
  have hInt2 : 0 < (16092518747383723035252 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((114536531211 : Int)-1) * 16092518747383723035252 < (1676363604722819241187 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16004125896194884195191 rfl
  have hInt4 : (1676363604722819241187 : Int) * 1099511627776 ≤ (114536531211 : Int) * 16092518747383723035252 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88392851188838840060 rfl
  have hBridge5 : (rup q11EdgeS003G037082P05AtanRatio) = N3.frac (114536531211) 1099511627776 := root129_rup_cert (114536531211 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G037082P05AtanUp = N3.frac (114536531211) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (114536531211 : Int) * 1099511627776 = (114536531211 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G037082P05AtanRatio) = q11EdgeS003G037082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G037082P05AtanH0 : Rat := ((1741277431251063443374409405676530791245014312601764260875362221271543456595402980992949130852024027888094874173815382457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS003G037082P05AtanH1 : Rat := ((1914941972991204845358782091716346846783734263295397931466499286802163049968604393121066018602591 : Rat) / (693 * 2 ^ 312))
def q11EdgeS003G037082P05AtanH2 : Rat := ((18984591089901262635984190167851688014131533202971131973737641353357798637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G037082P05AtanH3 : Rat := ((8967395487387970547398596654761665494151843493839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G037082P05AtanH4 : Rat := ((3295029115731586796297759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G037082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G037082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G037082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G037082P05AtanP1 : Rat := ((3279654245404826016025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G037082P05AtanP2 : Rat := ((10756131969401898749049542655500673556800625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G037082P05AtanP3 : Rat := ((35276393877583509396392630158069514239495055127606788563980015625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G037082P05AtanP4 : Rat := ((115694374943189568927067310847807484354210451660346411679671316546798138668186000390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G037082P05AtanP5 : Rat := ((379437547951889396456130420317828158242585560408514944315825497829131124200321813577612177404940812509765625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G037082P05AtanP6 : Rat := ((1244423965006411305725494372007776400105902560551399149186706791028598531790487105463260158403334709632769648265583024375244140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G037082P05AtanH6_exact : hsum (-q11EdgeS003G037082P05AtanDown ^ 2) 6 0 = q11EdgeS003G037082P05AtanH6 := by
  have hBridge1 : q11EdgeS003G037082P05AtanDown = N3.frac (57268265605) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57268265605 : Int) * (57268265605 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3279654245404826016025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G037082P05AtanDown * q11EdgeS003G037082P05AtanDown) = N3.frac (3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P05AtanDown ^ 2) = (q11EdgeS003G037082P05AtanDown * q11EdgeS003G037082P05AtanDown) := pow_two q11EdgeS003G037082P05AtanDown
  have hBridge8 : (q11EdgeS003G037082P05AtanDown ^ 2) = N3.frac (3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P05AtanDown ^ 2)) = N3.frac (-3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G037082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G037082P05AtanH5_exact : hsum (-q11EdgeS003G037082P05AtanDown ^ 2) 5 1 = q11EdgeS003G037082P05AtanH5 := by
  have hBridge1 : q11EdgeS003G037082P05AtanDown = N3.frac (57268265605) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57268265605 : Int) * (57268265605 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3279654245404826016025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G037082P05AtanDown * q11EdgeS003G037082P05AtanDown) = N3.frac (3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P05AtanDown ^ 2) = (q11EdgeS003G037082P05AtanDown * q11EdgeS003G037082P05AtanDown) := pow_two q11EdgeS003G037082P05AtanDown
  have hBridge8 : (q11EdgeS003G037082P05AtanDown ^ 2) = N3.frac (3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P05AtanDown ^ 2)) = N3.frac (-3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3279654245404826016025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P05AtanDown ^ 2)) * q11EdgeS003G037082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G037082P05AtanDown ^ 2)) * q11EdgeS003G037082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G037082P05AtanDown ^ 2)) * q11EdgeS003G037082P05AtanH6)) = q11EdgeS003G037082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P05AtanDown ^ 2) 5 0 q11EdgeS003G037082P05AtanH6 q11EdgeS003G037082P05AtanH5 q11EdgeS003G037082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0dd2719fe81b67ec : q11EdgeS003G037082P05AtanH4 = N3.frac (3295029115731586796297759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G037082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P05AtanH4_exact : hsum (-q11EdgeS003G037082P05AtanDown ^ 2) 4 2 = q11EdgeS003G037082P05AtanH4 := by
  have hBridge1 : q11EdgeS003G037082P05AtanDown = N3.frac (57268265605) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57268265605 : Int) * (57268265605 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3279654245404826016025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G037082P05AtanDown * q11EdgeS003G037082P05AtanDown) = N3.frac (3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P05AtanDown ^ 2) = (q11EdgeS003G037082P05AtanDown * q11EdgeS003G037082P05AtanDown) := pow_two q11EdgeS003G037082P05AtanDown
  have hBridge8 : (q11EdgeS003G037082P05AtanDown ^ 2) = N3.frac (3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P05AtanDown ^ 2)) = N3.frac (-3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P05AtanH4 = N3.frac (3295029115731586796297759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0dd2719fe81b67ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3279654245404826016025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3279654245404826016025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P05AtanDown ^ 2)) * q11EdgeS003G037082P05AtanH5) = N3.frac (-3279654245404826016025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3279654245404826016025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3295029115731586796297759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G037082P05AtanDown ^ 2)) * q11EdgeS003G037082P05AtanH5)) = N3.frac (3295029115731586796297759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3295029115731586796297759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3295029115731586796297759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G037082P05AtanDown ^ 2)) * q11EdgeS003G037082P05AtanH5)) = q11EdgeS003G037082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P05AtanDown ^ 2) 4 1 q11EdgeS003G037082P05AtanH5 q11EdgeS003G037082P05AtanH4 q11EdgeS003G037082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8d3efd5d12fc7a66 : q11EdgeS003G037082P05AtanH3 = N3.frac (8967395487387970547398596654761665494151843493839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G037082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P05AtanH3_exact : hsum (-q11EdgeS003G037082P05AtanDown ^ 2) 3 3 = q11EdgeS003G037082P05AtanH3 := by
  have hBridge1 : q11EdgeS003G037082P05AtanDown = N3.frac (57268265605) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57268265605 : Int) * (57268265605 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3279654245404826016025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G037082P05AtanDown * q11EdgeS003G037082P05AtanDown) = N3.frac (3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P05AtanDown ^ 2) = (q11EdgeS003G037082P05AtanDown * q11EdgeS003G037082P05AtanDown) := pow_two q11EdgeS003G037082P05AtanDown
  have hBridge8 : (q11EdgeS003G037082P05AtanDown ^ 2) = N3.frac (3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P05AtanDown ^ 2)) = N3.frac (-3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P05AtanH3 = N3.frac (8967395487387970547398596654761665494151843493839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8d3efd5d12fc7a66
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P05AtanH4 = N3.frac (3295029115731586796297759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0dd2719fe81b67ec
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3279654245404826016025 : Int) * (3295029115731586796297759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-10806556228141608426671892524333669995605587975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P05AtanDown ^ 2)) * q11EdgeS003G037082P05AtanH4) = N3.frac (-10806556228141608426671892524333669995605587975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-10806556228141608426671892524333669995605587975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8967395487387970547398596654761665494151843493839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G037082P05AtanDown ^ 2)) * q11EdgeS003G037082P05AtanH4)) = N3.frac (8967395487387970547398596654761665494151843493839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8967395487387970547398596654761665494151843493839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8967395487387970547398596654761665494151843493839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G037082P05AtanDown ^ 2)) * q11EdgeS003G037082P05AtanH4)) = q11EdgeS003G037082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P05AtanDown ^ 2) 3 2 q11EdgeS003G037082P05AtanH4 q11EdgeS003G037082P05AtanH3 q11EdgeS003G037082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6efbc6380470572d : q11EdgeS003G037082P05AtanH2 = N3.frac (18984591089901262635984190167851688014131533202971131973737641353357798637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G037082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P05AtanH2_exact : hsum (-q11EdgeS003G037082P05AtanDown ^ 2) 2 4 = q11EdgeS003G037082P05AtanH2 := by
  have hBridge1 : q11EdgeS003G037082P05AtanDown = N3.frac (57268265605) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57268265605 : Int) * (57268265605 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3279654245404826016025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G037082P05AtanDown * q11EdgeS003G037082P05AtanDown) = N3.frac (3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P05AtanDown ^ 2) = (q11EdgeS003G037082P05AtanDown * q11EdgeS003G037082P05AtanDown) := pow_two q11EdgeS003G037082P05AtanDown
  have hBridge8 : (q11EdgeS003G037082P05AtanDown ^ 2) = N3.frac (3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P05AtanDown ^ 2)) = N3.frac (-3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P05AtanH2 = N3.frac (18984591089901262635984190167851688014131533202971131973737641353357798637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6efbc6380470572d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P05AtanH3 = N3.frac (8967395487387970547398596654761665494151843493839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8d3efd5d12fc7a66
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3279654245404826016025 : Int) * (8967395487387970547398596654761665494151843493839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-29409956680436036556990616476045308012588173577035911434575159002769975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P05AtanDown ^ 2)) * q11EdgeS003G037082P05AtanH3) = N3.frac (-29409956680436036556990616476045308012588173577035911434575159002769975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-29409956680436036556990616476045308012588173577035911434575159002769975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18984591089901262635984190167851688014131533202971131973737641353357798637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G037082P05AtanDown ^ 2)) * q11EdgeS003G037082P05AtanH3)) = N3.frac (18984591089901262635984190167851688014131533202971131973737641353357798637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18984591089901262635984190167851688014131533202971131973737641353357798637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18984591089901262635984190167851688014131533202971131973737641353357798637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G037082P05AtanDown ^ 2)) * q11EdgeS003G037082P05AtanH3)) = q11EdgeS003G037082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P05AtanDown ^ 2) 2 3 q11EdgeS003G037082P05AtanH3 q11EdgeS003G037082P05AtanH2 q11EdgeS003G037082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_56d1b87a942d10db : q11EdgeS003G037082P05AtanH1 = N3.frac (1914941972991204845358782091716346846783734263295397931466499286802163049968604393121066018602591) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G037082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P05AtanH1_exact : hsum (-q11EdgeS003G037082P05AtanDown ^ 2) 1 5 = q11EdgeS003G037082P05AtanH1 := by
  have hBridge1 : q11EdgeS003G037082P05AtanDown = N3.frac (57268265605) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57268265605 : Int) * (57268265605 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3279654245404826016025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G037082P05AtanDown * q11EdgeS003G037082P05AtanDown) = N3.frac (3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P05AtanDown ^ 2) = (q11EdgeS003G037082P05AtanDown * q11EdgeS003G037082P05AtanDown) := pow_two q11EdgeS003G037082P05AtanDown
  have hBridge8 : (q11EdgeS003G037082P05AtanDown ^ 2) = N3.frac (3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P05AtanDown ^ 2)) = N3.frac (-3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P05AtanH1 = N3.frac (1914941972991204845358782091716346846783734263295397931466499286802163049968604393121066018602591) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_56d1b87a942d10db
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P05AtanH2 = N3.frac (18984591089901262635984190167851688014131533202971131973737641353357798637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6efbc6380470572d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3279654245404826016025 : Int) * (18984591089901262635984190167851688014131533202971131973737641353357798637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-12452578953053861802350775960084944127299895549862966415401539006168030716270478188716177031585 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P05AtanDown ^ 2)) * q11EdgeS003G037082P05AtanH2) = N3.frac (-12452578953053861802350775960084944127299895549862966415401539006168030716270478188716177031585) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-12452578953053861802350775960084944127299895549862966415401539006168030716270478188716177031585 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1914941972991204845358782091716346846783734263295397931466499286802163049968604393121066018602591 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G037082P05AtanDown ^ 2)) * q11EdgeS003G037082P05AtanH2)) = N3.frac (1914941972991204845358782091716346846783734263295397931466499286802163049968604393121066018602591) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1914941972991204845358782091716346846783734263295397931466499286802163049968604393121066018602591 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1914941972991204845358782091716346846783734263295397931466499286802163049968604393121066018602591 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G037082P05AtanDown ^ 2)) * q11EdgeS003G037082P05AtanH2)) = q11EdgeS003G037082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P05AtanDown ^ 2) 1 4 q11EdgeS003G037082P05AtanH2 q11EdgeS003G037082P05AtanH1 q11EdgeS003G037082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c7da11173c9cf66b : q11EdgeS003G037082P05AtanH0 = N3.frac (1741277431251063443374409405676530791245014312601764260875362221271543456595402980992949130852024027888094874173815382457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G037082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P05AtanH0_exact : hsum (-q11EdgeS003G037082P05AtanDown ^ 2) 0 6 = q11EdgeS003G037082P05AtanH0 := by
  have hBridge1 : q11EdgeS003G037082P05AtanDown = N3.frac (57268265605) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57268265605 : Int) * (57268265605 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3279654245404826016025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G037082P05AtanDown * q11EdgeS003G037082P05AtanDown) = N3.frac (3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P05AtanDown ^ 2) = (q11EdgeS003G037082P05AtanDown * q11EdgeS003G037082P05AtanDown) := pow_two q11EdgeS003G037082P05AtanDown
  have hBridge8 : (q11EdgeS003G037082P05AtanDown ^ 2) = N3.frac (3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P05AtanDown ^ 2)) = N3.frac (-3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P05AtanH0 = N3.frac (1741277431251063443374409405676530791245014312601764260875362221271543456595402980992949130852024027888094874173815382457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c7da11173c9cf66b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P05AtanH1 = N3.frac (1914941972991204845358782091716346846783734263295397931466499286802163049968604393121066018602591) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_56d1b87a942d10db
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3279654245404826016025 : Int) * (1914941972991204845358782091716346846783734263295397931466499286802163049968604393121066018602591 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-6280347571424498648590580845038768237882283521919229741480487793562795414041304044496406084631750612960690452272520775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P05AtanDown ^ 2)) * q11EdgeS003G037082P05AtanH1) = N3.frac (-6280347571424498648590580845038768237882283521919229741480487793562795414041304044496406084631750612960690452272520775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-6280347571424498648590580845038768237882283521919229741480487793562795414041304044496406084631750612960690452272520775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1741277431251063443374409405676530791245014312601764260875362221271543456595402980992949130852024027888094874173815382457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G037082P05AtanDown ^ 2)) * q11EdgeS003G037082P05AtanH1)) = N3.frac (1741277431251063443374409405676530791245014312601764260875362221271543456595402980992949130852024027888094874173815382457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1741277431251063443374409405676530791245014312601764260875362221271543456595402980992949130852024027888094874173815382457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1741277431251063443374409405676530791245014312601764260875362221271543456595402980992949130852024027888094874173815382457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G037082P05AtanDown ^ 2)) * q11EdgeS003G037082P05AtanH1)) = q11EdgeS003G037082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P05AtanDown ^ 2) 0 5 q11EdgeS003G037082P05AtanH1 q11EdgeS003G037082P05AtanH0 q11EdgeS003G037082P05AtanH1_exact hBridge33
theorem q11EdgeS003G037082P05AtanP0_exact : (q11EdgeS003G037082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G037082P05AtanP0 := by
  have hBridge1 : q11EdgeS003G037082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G037082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d0649817d8ba3e2c : q11EdgeS003G037082P05AtanP1 = N3.frac (3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G037082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P05AtanP1_exact : (q11EdgeS003G037082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G037082P05AtanP1 := by
  have hBridge1 : q11EdgeS003G037082P05AtanP1 = N3.frac (3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d0649817d8ba3e2c
  have hBridge2 : q11EdgeS003G037082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G037082P05AtanDown = N3.frac (57268265605) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57268265605 : Int) * (57268265605 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3279654245404826016025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G037082P05AtanDown * q11EdgeS003G037082P05AtanDown) = N3.frac (3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P05AtanDown ^ 2) = (q11EdgeS003G037082P05AtanDown * q11EdgeS003G037082P05AtanDown) := pow_two q11EdgeS003G037082P05AtanDown
  have hBridge10 : (q11EdgeS003G037082P05AtanDown ^ 2) = N3.frac (3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3279654245404826016025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3279654245404826016025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P05AtanP0 * (q11EdgeS003G037082P05AtanDown ^ 2)) = N3.frac (3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3279654245404826016025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3279654245404826016025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P05AtanP0 * (q11EdgeS003G037082P05AtanDown ^ 2)) = q11EdgeS003G037082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P05AtanDown ^ 2) 0 q11EdgeS003G037082P05AtanP0 q11EdgeS003G037082P05AtanP1 q11EdgeS003G037082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d751cf1a21a554d5 : q11EdgeS003G037082P05AtanP2 = N3.frac (10756131969401898749049542655500673556800625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G037082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P05AtanP2_exact : (q11EdgeS003G037082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G037082P05AtanP2 := by
  have hBridge1 : q11EdgeS003G037082P05AtanP2 = N3.frac (10756131969401898749049542655500673556800625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d751cf1a21a554d5
  have hBridge2 : q11EdgeS003G037082P05AtanP1 = N3.frac (3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d0649817d8ba3e2c
  have hBridge3 : q11EdgeS003G037082P05AtanDown = N3.frac (57268265605) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57268265605 : Int) * (57268265605 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3279654245404826016025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G037082P05AtanDown * q11EdgeS003G037082P05AtanDown) = N3.frac (3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P05AtanDown ^ 2) = (q11EdgeS003G037082P05AtanDown * q11EdgeS003G037082P05AtanDown) := pow_two q11EdgeS003G037082P05AtanDown
  have hBridge10 : (q11EdgeS003G037082P05AtanDown ^ 2) = N3.frac (3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3279654245404826016025 : Int) * (3279654245404826016025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (10756131969401898749049542655500673556800625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P05AtanP1 * (q11EdgeS003G037082P05AtanDown ^ 2)) = N3.frac (10756131969401898749049542655500673556800625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10756131969401898749049542655500673556800625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (10756131969401898749049542655500673556800625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P05AtanP1 * (q11EdgeS003G037082P05AtanDown ^ 2)) = q11EdgeS003G037082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P05AtanDown ^ 2) 1 q11EdgeS003G037082P05AtanP1 q11EdgeS003G037082P05AtanP2 q11EdgeS003G037082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_013008cb41fd0f6d : q11EdgeS003G037082P05AtanP3 = N3.frac (35276393877583509396392630158069514239495055127606788563980015625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G037082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P05AtanP3_exact : (q11EdgeS003G037082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G037082P05AtanP3 := by
  have hBridge1 : q11EdgeS003G037082P05AtanP3 = N3.frac (35276393877583509396392630158069514239495055127606788563980015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_013008cb41fd0f6d
  have hBridge2 : q11EdgeS003G037082P05AtanP2 = N3.frac (10756131969401898749049542655500673556800625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d751cf1a21a554d5
  have hBridge3 : q11EdgeS003G037082P05AtanDown = N3.frac (57268265605) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57268265605 : Int) * (57268265605 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3279654245404826016025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G037082P05AtanDown * q11EdgeS003G037082P05AtanDown) = N3.frac (3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P05AtanDown ^ 2) = (q11EdgeS003G037082P05AtanDown * q11EdgeS003G037082P05AtanDown) := pow_two q11EdgeS003G037082P05AtanDown
  have hBridge10 : (q11EdgeS003G037082P05AtanDown ^ 2) = N3.frac (3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10756131969401898749049542655500673556800625 : Int) * (3279654245404826016025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (35276393877583509396392630158069514239495055127606788563980015625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P05AtanP2 * (q11EdgeS003G037082P05AtanDown ^ 2)) = N3.frac (35276393877583509396392630158069514239495055127606788563980015625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35276393877583509396392630158069514239495055127606788563980015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (35276393877583509396392630158069514239495055127606788563980015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P05AtanP2 * (q11EdgeS003G037082P05AtanDown ^ 2)) = q11EdgeS003G037082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P05AtanDown ^ 2) 2 q11EdgeS003G037082P05AtanP2 q11EdgeS003G037082P05AtanP3 q11EdgeS003G037082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_13af90cf5646083a : q11EdgeS003G037082P05AtanP4 = N3.frac (115694374943189568927067310847807484354210451660346411679671316546798138668186000390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G037082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P05AtanP4_exact : (q11EdgeS003G037082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G037082P05AtanP4 := by
  have hBridge1 : q11EdgeS003G037082P05AtanP4 = N3.frac (115694374943189568927067310847807484354210451660346411679671316546798138668186000390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_13af90cf5646083a
  have hBridge2 : q11EdgeS003G037082P05AtanP3 = N3.frac (35276393877583509396392630158069514239495055127606788563980015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_013008cb41fd0f6d
  have hBridge3 : q11EdgeS003G037082P05AtanDown = N3.frac (57268265605) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57268265605 : Int) * (57268265605 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3279654245404826016025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G037082P05AtanDown * q11EdgeS003G037082P05AtanDown) = N3.frac (3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P05AtanDown ^ 2) = (q11EdgeS003G037082P05AtanDown * q11EdgeS003G037082P05AtanDown) := pow_two q11EdgeS003G037082P05AtanDown
  have hBridge10 : (q11EdgeS003G037082P05AtanDown ^ 2) = N3.frac (3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35276393877583509396392630158069514239495055127606788563980015625 : Int) * (3279654245404826016025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (115694374943189568927067310847807484354210451660346411679671316546798138668186000390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P05AtanP3 * (q11EdgeS003G037082P05AtanDown ^ 2)) = N3.frac (115694374943189568927067310847807484354210451660346411679671316546798138668186000390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (115694374943189568927067310847807484354210451660346411679671316546798138668186000390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (115694374943189568927067310847807484354210451660346411679671316546798138668186000390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P05AtanP3 * (q11EdgeS003G037082P05AtanDown ^ 2)) = q11EdgeS003G037082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P05AtanDown ^ 2) 3 q11EdgeS003G037082P05AtanP3 q11EdgeS003G037082P05AtanP4 q11EdgeS003G037082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2484fabcdaee8034 : q11EdgeS003G037082P05AtanP5 = N3.frac (379437547951889396456130420317828158242585560408514944315825497829131124200321813577612177404940812509765625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G037082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P05AtanP5_exact : (q11EdgeS003G037082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G037082P05AtanP5 := by
  have hBridge1 : q11EdgeS003G037082P05AtanP5 = N3.frac (379437547951889396456130420317828158242585560408514944315825497829131124200321813577612177404940812509765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2484fabcdaee8034
  have hBridge2 : q11EdgeS003G037082P05AtanP4 = N3.frac (115694374943189568927067310847807484354210451660346411679671316546798138668186000390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_13af90cf5646083a
  have hBridge3 : q11EdgeS003G037082P05AtanDown = N3.frac (57268265605) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57268265605 : Int) * (57268265605 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3279654245404826016025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G037082P05AtanDown * q11EdgeS003G037082P05AtanDown) = N3.frac (3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P05AtanDown ^ 2) = (q11EdgeS003G037082P05AtanDown * q11EdgeS003G037082P05AtanDown) := pow_two q11EdgeS003G037082P05AtanDown
  have hBridge10 : (q11EdgeS003G037082P05AtanDown ^ 2) = N3.frac (3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (115694374943189568927067310847807484354210451660346411679671316546798138668186000390625 : Int) * (3279654245404826016025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (379437547951889396456130420317828158242585560408514944315825497829131124200321813577612177404940812509765625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P05AtanP4 * (q11EdgeS003G037082P05AtanDown ^ 2)) = N3.frac (379437547951889396456130420317828158242585560408514944315825497829131124200321813577612177404940812509765625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (379437547951889396456130420317828158242585560408514944315825497829131124200321813577612177404940812509765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (379437547951889396456130420317828158242585560408514944315825497829131124200321813577612177404940812509765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P05AtanP4 * (q11EdgeS003G037082P05AtanDown ^ 2)) = q11EdgeS003G037082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P05AtanDown ^ 2) 4 q11EdgeS003G037082P05AtanP4 q11EdgeS003G037082P05AtanP5 q11EdgeS003G037082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b5770b0f88cd5d01 : q11EdgeS003G037082P05AtanP6 = N3.frac (1244423965006411305725494372007776400105902560551399149186706791028598531790487105463260158403334709632769648265583024375244140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G037082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P05AtanP6_exact : (q11EdgeS003G037082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G037082P05AtanP6 := by
  have hBridge1 : q11EdgeS003G037082P05AtanP6 = N3.frac (1244423965006411305725494372007776400105902560551399149186706791028598531790487105463260158403334709632769648265583024375244140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b5770b0f88cd5d01
  have hBridge2 : q11EdgeS003G037082P05AtanP5 = N3.frac (379437547951889396456130420317828158242585560408514944315825497829131124200321813577612177404940812509765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2484fabcdaee8034
  have hBridge3 : q11EdgeS003G037082P05AtanDown = N3.frac (57268265605) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57268265605 : Int) * (57268265605 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3279654245404826016025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G037082P05AtanDown * q11EdgeS003G037082P05AtanDown) = N3.frac (3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P05AtanDown ^ 2) = (q11EdgeS003G037082P05AtanDown * q11EdgeS003G037082P05AtanDown) := pow_two q11EdgeS003G037082P05AtanDown
  have hBridge10 : (q11EdgeS003G037082P05AtanDown ^ 2) = N3.frac (3279654245404826016025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (379437547951889396456130420317828158242585560408514944315825497829131124200321813577612177404940812509765625 : Int) * (3279654245404826016025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1244423965006411305725494372007776400105902560551399149186706791028598531790487105463260158403334709632769648265583024375244140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P05AtanP5 * (q11EdgeS003G037082P05AtanDown ^ 2)) = N3.frac (1244423965006411305725494372007776400105902560551399149186706791028598531790487105463260158403334709632769648265583024375244140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1244423965006411305725494372007776400105902560551399149186706791028598531790487105463260158403334709632769648265583024375244140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1244423965006411305725494372007776400105902560551399149186706791028598531790487105463260158403334709632769648265583024375244140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P05AtanP5 * (q11EdgeS003G037082P05AtanDown ^ 2)) = q11EdgeS003G037082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P05AtanDown ^ 2) 5 q11EdgeS003G037082P05AtanP5 q11EdgeS003G037082P05AtanP6 q11EdgeS003G037082P05AtanP5_exact hBridge19
def q11EdgeS003G037082P05AtanSeries : QI := ⟨((391800526949652691615540335062307467103468142694476450123118560807813085199045690510500249551510874936013235656226590863882706593629148308777155320389696295 : Rat) / (9009 * 2 ^ 507)), ((391800526953184551339665897969530522125621006247518340026883009872731315905501815635828715703218721711103594236811812397643129474435028494144088379755463897 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS003G037082P05AtanShifted : QI := ⟨((627768341651560156469840061443946612533602619974539201380524686693058005969793801100788775376391014259504507079805712899238559090969896259108134254564763369305056306814547 : Rat) / (4295825958251953125 * 2 ^ 507)), ((627768341653244278427464018486534063801575453132838728138202861418721923131115726235797612080116415813476686458122984892405550059653143104055841838472162197592402096005549 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G037082P05AtanPositive : QI := ⟨((2199547695756484350719626878469691333772818200911585900510208067130181538073071487217401356144967489397299293277943066671343133468146184948569130326886107351172846894734931 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2199547695758168472686250461973013752724796413091711550547402760469371447265782258768174984527101616862203900714660018398327366300020712518529666970919812791403990506512813 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G037082P05AtanValue : QI := ⟨((335906756503 : Rat) / 274877906944), ((671813513007 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_09dc92103214e15d : q11EdgeS003G037082P05AtanSeries.lo = N3.frac (391800526949652691615540335062307467103468142694476450123118560807813085199045690510500249551510874936013235656226590863882706593629148308777155320389696295) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G037082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e98b0890f52d5054 : q11EdgeS003G037082P05AtanSeries.hi = N3.frac (391800526953184551339665897969530522125621006247518340026883009872731315905501815635828715703218721711103594236811812397643129474435028494144088379755463897) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G037082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P05AtanSeries_exact : atser q11EdgeS003G037082P05AtanRatio = q11EdgeS003G037082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G037082P05AtanRatio q11EdgeS003G037082P05AtanDown q11EdgeS003G037082P05AtanUp q11EdgeS003G037082P05AtanH0 q11EdgeS003G037082P05AtanP6 q11EdgeS003G037082P05AtanSeries
    q11EdgeS003G037082P05AtanDown_exact q11EdgeS003G037082P05AtanUp_exact q11EdgeS003G037082P05AtanH0_exact q11EdgeS003G037082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P05AtanDown = N3.frac (57268265605) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G037082P05AtanUp = N3.frac (114536531211) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G037082P05AtanH0 = N3.frac (1741277431251063443374409405676530791245014312601764260875362221271543456595402980992949130852024027888094874173815382457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c7da11173c9cf66b
  have hBridge7 : q11EdgeS003G037082P05AtanP6 = N3.frac (1244423965006411305725494372007776400105902560551399149186706791028598531790487105463260158403334709632769648265583024375244140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b5770b0f88cd5d01
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (57268265605 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57268265605 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G037082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (57268265605 : Int) * (1741277431251063443374409405676530791245014312601764260875362221271543456595402980992949130852024027888094874173815382457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (99719938424878028713871555304293760067980288286104334283406753488361531500605326937512977457887611980937344471625114258782133491485 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G037082P05AtanDown * q11EdgeS003G037082P05AtanH0) = N3.frac (99719938424878028713871555304293760067980288286104334283406753488361531500605326937512977457887611980937344471625114258782133491485) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (57268265605 : Int) * (1244423965006411305725494372007776400105902560551399149186706791028598531790487105463260158403334709632769648265583024375244140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (71266002153214388184162468916074016006715577965907121729995344243883011869490651767997629320656544868965004228655836220100670632032470703125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G037082P05AtanDown * q11EdgeS003G037082P05AtanP6) = N3.frac (71266002153214388184162468916074016006715577965907121729995344243883011869490651767997629320656544868965004228655836220100670632032470703125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (71266002153214388184162468916074016006715577965907121729995344243883011869490651767997629320656544868965004228655836220100670632032470703125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (71266002153214388184162468916074016006715577965907121729995344243883011869490651767997629320656544868965004228655836220100670632032470703125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G037082P05AtanDown * q11EdgeS003G037082P05AtanP6) / (13 : Rat)) = N3.frac (71266002153214388184162468916074016006715577965907121729995344243883011869490651767997629320656544868965004228655836220100670632032470703125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((99719938424878028713871555304293760067980288286104334283406753488361531500605326937512977457887611980937344471625114258782133491485 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (71266002153214388184162468916074016006715577965907121729995344243883011869490651767997629320656544868965004228655836220100670632032470703125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (391800526949652691615540335062307467103468142694476450123118560807813085199045690510500249551510874936013235656226590863882706593629148308777155320389696295 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G037082P05AtanDown * q11EdgeS003G037082P05AtanH0) - ((q11EdgeS003G037082P05AtanDown * q11EdgeS003G037082P05AtanP6) / (13 : Rat))) = N3.frac (391800526949652691615540335062307467103468142694476450123118560807813085199045690510500249551510874936013235656226590863882706593629148308777155320389696295) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((99719938424878028713871555304293760067980288286104334283406753488361531500605326937512977457887611980937344471625114258782133491485 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (71266002153214388184162468916074016006715577965907121729995344243883011869490651767997629320656544868965004228655836220100670632032470703125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (391800526949751466294524690204330716285385821280661757914179308078530858746167712364951363594861319650251665627414976359743623582630207838273152324784227545 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G037082P05AtanDown * q11EdgeS003G037082P05AtanH0) + ((q11EdgeS003G037082P05AtanDown * q11EdgeS003G037082P05AtanP6) / (13 : Rat))) = N3.frac (391800526949751466294524690204330716285385821280661757914179308078530858746167712364951363594861319650251665627414976359743623582630207838273152324784227545) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((114536531211 : Int) * 549755813888 - (57268265605 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G037082P05AtanUp - q11EdgeS003G037082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((391800526949751466294524690204330716285385821280661757914179308078530858746167712364951363594861319650251665627414976359743623582630207838273152324784227545 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (391800526953184551339665897969530522125621006247518340026883009872731315905501815635828715703218721711103594236811812397643129474435028494144088379755463897 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G037082P05AtanDown * q11EdgeS003G037082P05AtanH0) + ((q11EdgeS003G037082P05AtanDown * q11EdgeS003G037082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G037082P05AtanUp - q11EdgeS003G037082P05AtanDown)) = N3.frac (391800526953184551339665897969530522125621006247518340026883009872731315905501815635828715703218721711103594236811812397643129474435028494144088379755463897) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G037082P05AtanSeries.lo = N3.frac (391800526949652691615540335062307467103468142694476450123118560807813085199045690510500249551510874936013235656226590863882706593629148308777155320389696295) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_09dc92103214e15d
  have hBridge52 : q11EdgeS003G037082P05AtanSeries.hi = N3.frac (391800526953184551339665897969530522125621006247518340026883009872731315905501815635828715703218721711103594236811812397643129474435028494144088379755463897) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e98b0890f52d5054
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (391800526949652691615540335062307467103468142694476450123118560807813085199045690510500249551510874936013235656226590863882706593629148308777155320389696295 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (391800526949652691615540335062307467103468142694476450123118560807813085199045690510500249551510874936013235656226590863882706593629148308777155320389696295 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G037082P05AtanDown * q11EdgeS003G037082P05AtanH0) - ((q11EdgeS003G037082P05AtanDown * q11EdgeS003G037082P05AtanP6) / (13 : Rat))) = q11EdgeS003G037082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (391800526953184551339665897969530522125621006247518340026883009872731315905501815635828715703218721711103594236811812397643129474435028494144088379755463897 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (391800526953184551339665897969530522125621006247518340026883009872731315905501815635828715703218721711103594236811812397643129474435028494144088379755463897 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G037082P05AtanDown * q11EdgeS003G037082P05AtanH0) + ((q11EdgeS003G037082P05AtanDown * q11EdgeS003G037082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G037082P05AtanUp - q11EdgeS003G037082P05AtanDown)) = q11EdgeS003G037082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d6af0a44b66b3d9f : q11EdgeS003G037082P05AtanShifted.lo = N3.frac (627768341651560156469840061443946612533602619974539201380524686693058005969793801100788775376391014259504507079805712899238559090969896259108134254564763369305056306814547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G037082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_78dd3cb896579f3e : q11EdgeS003G037082P05AtanShifted.hi = N3.frac (627768341653244278427464018486534063801575453132838728138202861418721923131115726235797612080116415813476686458122984892405550059653143104055841838472162197592402096005549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G037082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P05AtanShifted_exact : atanS q11EdgeS003G037082P05AtanReduced = q11EdgeS003G037082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G037082P05AtanReduced q11EdgeS003G037082P05AtanRatio q11EdgeS003G037082P05AtanIndex q11EdgeS003G037082P05AtanSeries q11EdgeS003G037082P05AtanShifted
    q11EdgeS003G037082P05AtanIndex_exact q11EdgeS003G037082P05AtanRatio_exact q11EdgeS003G037082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G037082P05AtanSeries.lo = N3.frac (391800526949652691615540335062307467103468142694476450123118560807813085199045690510500249551510874936013235656226590863882706593629148308777155320389696295) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_09dc92103214e15d
  have hBridge9 : q11EdgeS003G037082P05AtanSeries.hi = N3.frac (391800526953184551339665897969530522125621006247518340026883009872731315905501815635828715703218721711103594236811812397643129474435028494144088379755463897) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e98b0890f52d5054
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (391800526949652691615540335062307467103468142694476450123118560807813085199045690510500249551510874936013235656226590863882706593629148308777155320389696295 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (627768341651560156469840061443946612533602619974539201380524686693058005969793801100788775376391014259504507079805712899238559090969896259108134254564763369305056306814547 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G037082P05AtanSeries.lo) = N3.frac (627768341651560156469840061443946612533602619974539201380524686693058005969793801100788775376391014259504507079805712899238559090969896259108134254564763369305056306814547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (391800526953184551339665897969530522125621006247518340026883009872731315905501815635828715703218721711103594236811812397643129474435028494144088379755463897 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (627768341653244278427464018486534063801575453132838728138202861418721923131115726235797612080116415813476686458122984892405550059653143104055841838472162197592402096005549 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G037082P05AtanSeries.hi) = N3.frac (627768341653244278427464018486534063801575453132838728138202861418721923131115726235797612080116415813476686458122984892405550059653143104055841838472162197592402096005549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G037082P05AtanShifted.lo = N3.frac (627768341651560156469840061443946612533602619974539201380524686693058005969793801100788775376391014259504507079805712899238559090969896259108134254564763369305056306814547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d6af0a44b66b3d9f
  have hBridge21 : q11EdgeS003G037082P05AtanShifted.hi = N3.frac (627768341653244278427464018486534063801575453132838728138202861418721923131115726235797612080116415813476686458122984892405550059653143104055841838472162197592402096005549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_78dd3cb896579f3e
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (627768341651560156469840061443946612533602619974539201380524686693058005969793801100788775376391014259504507079805712899238559090969896259108134254564763369305056306814547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (627768341651560156469840061443946612533602619974539201380524686693058005969793801100788775376391014259504507079805712899238559090969896259108134254564763369305056306814547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G037082P05AtanSeries.lo) = q11EdgeS003G037082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (627768341653244278427464018486534063801575453132838728138202861418721923131115726235797612080116415813476686458122984892405550059653143104055841838472162197592402096005549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (627768341653244278427464018486534063801575453132838728138202861418721923131115726235797612080116415813476686458122984892405550059653143104055841838472162197592402096005549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G037082P05AtanSeries.hi) = q11EdgeS003G037082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G037082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_cce9cde319aefad3 : q11EdgeS003G037082P05AtanPositive.lo = N3.frac (2199547695756484350719626878469691333772818200911585900510208067130181538073071487217401356144967489397299293277943066671343133468146184948569130326886107351172846894734931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G037082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8ee14a9b0663e415 : q11EdgeS003G037082P05AtanPositive.hi = N3.frac (2199547695758168472686250461973013752724796413091711550547402760469371447265782258768174984527101616862203900714660018398327366300020712518529666970919812791403990506512813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G037082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P05AtanPositive_exact : atanP q11EdgeS003G037082P05AtanMagnitude = q11EdgeS003G037082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G037082P05AtanMagnitude q11EdgeS003G037082P05AtanReduced q11EdgeS003G037082P05AtanShifted q11EdgeS003G037082P05AtanPositive
    q11EdgeS003G037082P05AtanReduced_exact q11EdgeS003G037082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P05AtanMagnitude = N3.frac (3687865375577180758813) (1341057245075000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1341057245075000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1341057245074999999999 rfl
  have hInt7 : (1 : Int) * 1341057245075000000000 < (3687865375577180758813 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2346808130502180758812 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G037082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G037082P05AtanShifted.lo = N3.frac (627768341651560156469840061443946612533602619974539201380524686693058005969793801100788775376391014259504507079805712899238559090969896259108134254564763369305056306814547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d6af0a44b66b3d9f
  have hBridge24 : q11EdgeS003G037082P05AtanShifted.hi = N3.frac (627768341653244278427464018486534063801575453132838728138202861418721923131115726235797612080116415813476686458122984892405550059653143104055841838472162197592402096005549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_78dd3cb896579f3e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (627768341653244278427464018486534063801575453132838728138202861418721923131115726235797612080116415813476686458122984892405550059653143104055841838472162197592402096005549 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2199547695756484350719626878469691333772818200911585900510208067130181538073071487217401356144967489397299293277943066671343133468146184948569130326886107351172846894734931 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G037082P05AtanShifted.hi) = N3.frac (2199547695756484350719626878469691333772818200911585900510208067130181538073071487217401356144967489397299293277943066671343133468146184948569130326886107351172846894734931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (627768341651560156469840061443946612533602619974539201380524686693058005969793801100788775376391014259504507079805712899238559090969896259108134254564763369305056306814547 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2199547695758168472686250461973013752724796413091711550547402760469371447265782258768174984527101616862203900714660018398327366300020712518529666970919812791403990506512813 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G037082P05AtanShifted.lo) = N3.frac (2199547695758168472686250461973013752724796413091711550547402760469371447265782258768174984527101616862203900714660018398327366300020712518529666970919812791403990506512813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G037082P05AtanPositive.lo = N3.frac (2199547695756484350719626878469691333772818200911585900510208067130181538073071487217401356144967489397299293277943066671343133468146184948569130326886107351172846894734931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cce9cde319aefad3
  have hBridge46 : q11EdgeS003G037082P05AtanPositive.hi = N3.frac (2199547695758168472686250461973013752724796413091711550547402760469371447265782258768174984527101616862203900714660018398327366300020712518529666970919812791403990506512813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8ee14a9b0663e415
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2199547695756484350719626878469691333772818200911585900510208067130181538073071487217401356144967489397299293277943066671343133468146184948569130326886107351172846894734931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2199547695756484350719626878469691333772818200911585900510208067130181538073071487217401356144967489397299293277943066671343133468146184948569130326886107351172846894734931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G037082P05AtanShifted.hi) = q11EdgeS003G037082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2199547695758168472686250461973013752724796413091711550547402760469371447265782258768174984527101616862203900714660018398327366300020712518529666970919812791403990506512813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2199547695758168472686250461973013752724796413091711550547402760469371447265782258768174984527101616862203900714660018398327366300020712518529666970919812791403990506512813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G037082P05AtanShifted.lo) = q11EdgeS003G037082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G037082P05AtanValue_exact : atanI q11EdgeS003G037082P05AtanArgument = q11EdgeS003G037082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G037082P05AtanArgument q11EdgeS003G037082P05AtanMagnitude q11EdgeS003G037082P05AtanPositive q11EdgeS003G037082P05AtanValue
    q11EdgeS003G037082P05AtanMagnitude_exact q11EdgeS003G037082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P05AtanArgument = N3.frac (3687865375577180758813) (1341057245075000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1341057245075000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1341057245074999999999 rfl
  have hInt7 : (0 : Int) * 1341057245075000000000 ≤ (3687865375577180758813 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3687865375577180758813 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G037082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G037082P05AtanPositive.lo = N3.frac (2199547695756484350719626878469691333772818200911585900510208067130181538073071487217401356144967489397299293277943066671343133468146184948569130326886107351172846894734931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cce9cde319aefad3
  have hBridge10 : q11EdgeS003G037082P05AtanPositive.hi = N3.frac (2199547695758168472686250461973013752724796413091711550547402760469371447265782258768174984527101616862203900714660018398327366300020712518529666970919812791403990506512813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8ee14a9b0663e415
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1343627026012 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2199547695756484350719626878469691333772818200911585900510208067130181538073071487217401356144967489397299293277943066671343133468146184948569130326886107351172846894734931 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 916931967792467076154514391219843083263566488228408082458040753297687683181359888122077137398873336644337625180444570994138839586229957577075893063824551962030907857043456 rfl
  have hInt13 : (2199547695756484350719626878469691333772818200911585900510208067130181538073071487217401356144967489397299293277943066671343133468146184948569130326886107351172846894734931 : Int) * 1099511627776 < ((1343627026012 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 882993324354526460646561413145381572639737234476790323819728529855270652500385294064408474281062610119110747457811574008426972439031364811683671453551448037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS003G037082P05AtanPositive.lo) = N3.frac (1343627026012) 1099511627776 := root129_rdn_cert (1343627026012 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1343627026014 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2199547695758168472686250461973013752724796413091711550547402760469371447265782258768174984527101616862203900714660018398327366300020712518529666970919812791403990506512813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 968718360541088179761732152898014476816525954129261894182113419815775849259598680469599371417670625187819755251436610452516973399268000752312075743899942237953751030693887 rfl
  have hInt17 : (2199547695758168472686250461973013752724796413091711550547402760469371447265782258768174984527101616862203900714660018398327366300020712518529666970919812791403990506512813 : Int) * 1099511627776 ≤ (1343627026014 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 831206931605905357039343651467210179086777768575936512095655863337182486422146501716886240262265321575628617386819534550048838625993321636447488773476057762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS003G037082P05AtanPositive.hi) = N3.frac (1343627026014) 1099511627776 := root129_rup_cert (1343627026014 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G037082P05AtanValue.lo = N3.frac (335906756503) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G037082P05AtanValue.hi = N3.frac (671813513007) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1343627026012 : Int) * 274877906944 = (335906756503 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G037082P05AtanPositive.lo) = q11EdgeS003G037082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1343627026014 : Int) * 549755813888 = (671813513007 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G037082P05AtanPositive.hi) = q11EdgeS003G037082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G037082P05 : EV := ⟨⟨((-243226076229 : Rat) / 1099511627776), ((-243226076225 : Rat) / 1099511627776)⟩, ⟨((873968838227 : Rat) / 2199023255552), ((873968838229 : Rat) / 2199023255552)⟩, ⟨((335906756503 : Rat) / 274877906944), ((671813513007 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G037082P05AtU_exact : edge q11EdgeS003G037082P05U q11EdgeS003G037082Y = q11EdgeS003G037082P05 := by
  refine q11Edge082_exact q11EdgeS003G037082P05U q11EdgeS003G037082Y q11EdgeS003G037082P05LogArgument q11EdgeS003G037082P05AtanArgument q11EdgeS003G037082P05LogValue q11EdgeS003G037082P05AtanValue q11EdgeS003G037082P05
    q11EdgeS003G037082P05LogArgument_exact q11EdgeS003G037082P05AtanArgument_exact q11EdgeS003G037082P05LogValue_exact q11EdgeS003G037082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P05U = N3.frac (3687865375577180758813) (2637177745242703122500) := rfl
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
  have hInt18 : (0 : Int) * 2637177745242703122500 ≤ (3687865375577180758813 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3687865375577180758813 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G037082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1054871098097081249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1054871098097081248 rfl
  have hInt22 : (0 : Int) * 1054871098097081249 ≤ (536422898030000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 536422898030000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G037082P05LogValue.lo = N3.frac (873968838227) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G037082P05LogValue.hi = N3.frac (873968838229) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (873968838227 : Int) * (2199023255552 : Int) = (873968838227 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P05LogValue.lo) = N3.frac (873968838227) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (873968838229 : Int) * (2199023255552 : Int) = (873968838229 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P05LogValue.hi) = N3.frac (873968838229) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G037082P05AtanValue.lo = N3.frac (335906756503) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G037082P05AtanValue.hi = N3.frac (671813513007) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((873968838227 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1325054417325 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1325054417325) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2637177745242703122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (231968607632515676032503434444800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3687865375577180758813 : Int) * (-1325054417325 : Int) * (231968607632515676032503434444800 : Int) = (-195464892256338541437406442945409 : Int) * 2637177745242703122500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P05LogValue.lo) - (1 : Rat))) = N3.frac (-195464892256338541437406442945409) (231968607632515676032503434444800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2265318433911285898754916352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (536422898030000000 : Int) * (335906756503 : Int) * (2265318433911285898754916352 : Int) = (1407719342118725065539765625 : Int) * 1054871098097081249 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G037082Y * q11EdgeS003G037082P05AtanValue.lo) = N3.frac (1407719342118725065539765625) (2265318433911285898754916352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (231968607632515676032503434444800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2265318433911285898754916352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (231968607632515676032503434444800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-195464892256338541437406442945409 : Int) * 2265318433911285898754916352 + (1407719342118725065539765625 : Int) * 231968607632515676032503434444800) * (231968607632515676032503434444800 : Int) = (-51314431623381094726134442945409 : Int) * 231968607632515676032503434444800 * 2265318433911285898754916352 := rfl
  have hBridge57 : ((q11EdgeS003G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P05AtanValue.lo)) = N3.frac (-51314431623381094726134442945409) (231968607632515676032503434444800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((873968838229 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1325054417323 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1325054417323) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2637177745242703122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5799215190812891900812585861120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3687865375577180758813 : Int) * (-1325054417323 : Int) * (5799215190812891900812585861120000 : Int) = (-4886622306401087805184006712117599 : Int) * 2637177745242703122500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P05LogValue.hi) - (1 : Rat))) = N3.frac (-4886622306401087805184006712117599) (5799215190812891900812585861120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4530636867822571797509832704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (536422898030000000 : Int) * (671813513007 : Int) * (4530636867822571797509832704 : Int) = (2815438684241640934970390625 : Int) * 1054871098097081249 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G037082Y * q11EdgeS003G037082P05AtanValue.hi) = N3.frac (2815438684241640934970390625) (4530636867822571797509832704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5799215190812891900812585861120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4530636867822571797509832704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5799215190812891900812585861120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4886622306401087805184006712117599 : Int) * 4530636867822571797509832704 + (2815438684241640934970390625 : Int) * 5799215190812891900812585861120000) * (5799215190812891900812585861120000 : Int) = (-1282860790571787408421906712117599 : Int) * 5799215190812891900812585861120000 * 4530636867822571797509832704 := rfl
  have hBridge77 : ((q11EdgeS003G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P05AtanValue.hi)) = N3.frac (-1282860790571787408421906712117599) (5799215190812891900812585861120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (231968607632515676032503434444800 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-243226076229 : Int) * 231968607632515676032503434444800 ≤ (-51314431623381094726134442945409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 137251394602218336849579596578816 rfl
  have hInt80 : (-51314431623381094726134442945409 : Int) * 1099511627776 < ((-243226076229 : Int)+1) * 231968607632515676032503434444800 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94717213030297339182923837865983 rfl
  have hBridge81 : (rdn ((q11EdgeS003G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P05AtanValue.lo))) = N3.frac (-243226076229) 1099511627776 := root129_rdn_cert (-243226076229 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5799215190812891900812585861120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-243226076225 : Int)-1) * 5799215190812891900812585861120000 < (-1282860790571787408421906712117599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41373154748859578901469306290175 rfl
  have hInt84 : (-1282860790571787408421906712117599 : Int) * 1099511627776 ≤ (-243226076225 : Int) * 5799215190812891900812585861120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5757842036064032321911116554829824 rfl
  have hBridge85 : (rup ((q11EdgeS003G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P05AtanValue.hi))) = N3.frac (-243226076225) 1099511627776 := root129_rup_cert (-243226076225 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G037082P05.g.lo = N3.frac (-243226076229) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-243226076229 : Int) * 1099511627776 = (-243226076229 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P05AtanValue.lo))) = q11EdgeS003G037082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G037082P05.g.hi = N3.frac (-243226076225) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-243226076225 : Int) * 1099511627776 = (-243226076225 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P05AtanValue.hi))) = q11EdgeS003G037082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G037082P05.l.lo = N3.frac (873968838227) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (873968838227 : Int) * 2199023255552 = (873968838227 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P05LogValue.lo) = q11EdgeS003G037082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G037082P05.l.hi = N3.frac (873968838229) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (873968838229 : Int) * 2199023255552 = (873968838229 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P05LogValue.hi) = q11EdgeS003G037082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G037082P05.a.lo = N3.frac (335906756503) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (335906756503 : Int) * 274877906944 = (335906756503 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G037082P05AtanValue.lo = q11EdgeS003G037082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G037082P05.a.hi = N3.frac (671813513007) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (671813513007 : Int) * 549755813888 = (671813513007 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G037082P05AtanValue.hi = q11EdgeS003G037082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G037082P05_exact : edge (q11EdgeS003G037082X - pinnedEdge 5) q11EdgeS003G037082Y = q11EdgeS003G037082P05 := by
  rw [q11EdgeS003G037082P05U_exact]
  exact q11EdgeS003G037082P05AtU_exact

end Li2Lean.P0.Q11Data
end
