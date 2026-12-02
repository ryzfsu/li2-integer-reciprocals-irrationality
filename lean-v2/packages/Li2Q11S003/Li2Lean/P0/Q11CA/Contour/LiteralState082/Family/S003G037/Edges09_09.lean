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
def q11EdgeS003G037082F00U : Rat := ((14627969550571795104501 : Rat) / 5274355490485406245000)
def q11EdgeS003G037082F00LogArgument : Rat := ((221171231310728199702308841530631309510459001 : Rat) / 27818825840013550286627689322685000025000000)
def q11EdgeS003G037082F00AtanArgument : Rat := ((14627969550571795104501 : Rat) / 2682114490150000000000)
theorem q11EdgeS003G037082F00U_exact : q11EdgeS003G037082X + frequencyEdge 0 = q11EdgeS003G037082F00U := by
  have hBridge1 : q11EdgeS003G037082X = N3.frac (11990791805329091982001) (5274355490485406245000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11990791805329091982001 : Int) * 2 + (1 : Int) * 5274355490485406245000) * (5274355490485406245000 : Int) = (14627969550571795104501 : Int) * 5274355490485406245000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G037082X + frequencyEdge 0) = N3.frac (14627969550571795104501) (5274355490485406245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G037082F00U = N3.frac (14627969550571795104501) (5274355490485406245000) := rfl
  have hInt9 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14627969550571795104501 : Int) * 5274355490485406245000 = (14627969550571795104501 : Int) * 5274355490485406245000 := rfl
  have hBridge12 : (q11EdgeS003G037082X + frequencyEdge 0) = q11EdgeS003G037082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G037082F00LogArgument_exact : q11EdgeS003G037082F00U ^ 2 + q11EdgeS003G037082Y ^ 2 = q11EdgeS003G037082F00LogArgument := by
  have hBridge1 : q11EdgeS003G037082F00U = N3.frac (14627969550571795104501) (5274355490485406245000) := rfl
  have hInt2 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14627969550571795104501 : Int) * (14627969550571795104501 : Int) * (27818825840013550286627689322685000025000000 : Int) = (213977493172455605255286341530631309510459001 : Int) * 5274355490485406245000 * 5274355490485406245000 := rfl
  have hBridge6 : (q11EdgeS003G037082F00U * q11EdgeS003G037082F00U) = N3.frac (213977493172455605255286341530631309510459001) (27818825840013550286627689322685000025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F00U ^ 2) = (q11EdgeS003G037082F00U * q11EdgeS003G037082F00U) := pow_two q11EdgeS003G037082F00U
  have hBridge8 : (q11EdgeS003G037082F00U ^ 2) = N3.frac (213977493172455605255286341530631309510459001) (27818825840013550286627689322685000025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082Y = N3.frac (536422898030000000) (1054871098097081249) := rfl
  have hInt10 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1112753033600542011465107572907400001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (536422898030000000 : Int) * (536422898030000000 : Int) * (1112753033600542011465107572907400001 : Int) = (287749525530903777880900000000000000 : Int) * 1054871098097081249 * 1054871098097081249 := rfl
  have hBridge14 : (q11EdgeS003G037082Y * q11EdgeS003G037082Y) = N3.frac (287749525530903777880900000000000000) (1112753033600542011465107572907400001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G037082Y ^ 2) = (q11EdgeS003G037082Y * q11EdgeS003G037082Y) := pow_two q11EdgeS003G037082Y
  have hBridge16 : (q11EdgeS003G037082Y ^ 2) = N3.frac (287749525530903777880900000000000000) (1112753033600542011465107572907400001) := hBridge15.trans hBridge14
  have hInt17 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1112753033600542011465107572907400001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((213977493172455605255286341530631309510459001 : Int) * 1112753033600542011465107572907400001 + (287749525530903777880900000000000000 : Int) * 27818825840013550286627689322685000025000000) * (27818825840013550286627689322685000025000000 : Int) = (221171231310728199702308841530631309510459001 : Int) * 27818825840013550286627689322685000025000000 * 1112753033600542011465107572907400001 := rfl
  have hBridge21 : ((q11EdgeS003G037082F00U ^ 2) + (q11EdgeS003G037082Y ^ 2)) = N3.frac (221171231310728199702308841530631309510459001) (27818825840013550286627689322685000025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G037082F00LogArgument = N3.frac (221171231310728199702308841530631309510459001) (27818825840013550286627689322685000025000000) := rfl
  have hInt23 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (221171231310728199702308841530631309510459001 : Int) * 27818825840013550286627689322685000025000000 = (221171231310728199702308841530631309510459001 : Int) * 27818825840013550286627689322685000025000000 := rfl
  have hBridge26 : ((q11EdgeS003G037082F00U ^ 2) + (q11EdgeS003G037082Y ^ 2)) = q11EdgeS003G037082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G037082F00AtanArgument_exact : q11EdgeS003G037082F00U / q11EdgeS003G037082Y = q11EdgeS003G037082F00AtanArgument := by
  have hBridge1 : q11EdgeS003G037082F00U = N3.frac (14627969550571795104501) (5274355490485406245000) := rfl
  have hBridge2 : q11EdgeS003G037082Y = N3.frac (536422898030000000) (1054871098097081249) := rfl
  have hInt3 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (536422898030000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14627969550571795104501 : Int) * 1054871098097081249 * (2682114490150000000000 : Int) = (14627969550571795104501 : Int) * 5274355490485406245000 * (536422898030000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G037082F00U / q11EdgeS003G037082Y) = N3.frac (14627969550571795104501) (2682114490150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G037082F00AtanArgument = N3.frac (14627969550571795104501) (2682114490150000000000) := rfl
  have hInt10 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14627969550571795104501 : Int) * 2682114490150000000000 = (14627969550571795104501 : Int) * 2682114490150000000000 := rfl
  have hBridge13 : (q11EdgeS003G037082F00U / q11EdgeS003G037082Y) = q11EdgeS003G037082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G037082F00LogK : Int := 3
def q11EdgeS003G037082F00LogDown : Rat := ((1092696821363 : Rat) / 1099511627776)
def q11EdgeS003G037082F00LogUp : Rat := ((273174205341 : Rat) / 274877906944)
def q11EdgeS003G037082F00LogY : Rat := ((-6814806413 : Rat) / 2192208449139)
theorem q11EdgeS003G037082F00LogK_exact : logRed q11EdgeS003G037082F00LogArgument = q11EdgeS003G037082F00LogK := by
  have hBridge1 : q11EdgeS003G037082F00LogArgument = N3.frac (221171231310728199702308841530631309510459001) (27818825840013550286627689322685000025000000) := rfl
  have hInt2 : (27818825840013550286627689322685000025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6081384607861798394891138498241758945541001 : Int) * 221171231310728199702308841530631309510459001 + (-48349536013136375050501824576349929559559271 : Int) * 27818825840013550286627689322685000025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G037082F00LogArgument.num = (221171231310728199702308841530631309510459001 : Int) ∧ q11EdgeS003G037082F00LogArgument.den = (27818825840013550286627689322685000025000000 : Nat) := N3.canonical hInt2 (6081384607861798394891138498241758945541001) (-48349536013136375050501824576349929559559271) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 221171231310728199702308841530631309510459001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (221171231310728199702308841530631309510459001 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 221171231310728199702308841530631309510459001 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 27818825840013550286627689322685000025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (27818825840013550286627689322685000025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 27818825840013550286627689322685000025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (222550606720108402293021514581480000200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (221171231310728199702308841530631309510459001 : Int) * 1 * (222550606720108402293021514581480000200000000 : Int) = (221171231310728199702308841530631309510459001 : Int) * 27818825840013550286627689322685000025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G037082F00LogArgument / pow2z (3 : Int)) = N3.frac (221171231310728199702308841530631309510459001) (222550606720108402293021514581480000200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (222550606720108402293021514581480000200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 222550606720108402293021514581480000199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (221171231310728199702308841530631309510459001 : Int) * 3 ≤ (4 : Int) * 222550606720108402293021514581480000200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 226688732948249010065159533734026072268622997 rfl
  have hBridge42 : (q11EdgeS003G037082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (222550606720108402293021514581480000200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 222550606720108402293021514581480000199999999 rfl
  have hInt45 : (2 : Int) * 222550606720108402293021514581480000200000000 ≤ (221171231310728199702308841530631309510459001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 218412480491967794520883495428933928131377003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G037082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G037082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G037082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 221171231310728199702308841530631309510459001 : Int) - (Nat.log2 27818825840013550286627689322685000025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G037082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS003G037082F00LogDown_exact : rdn (q11EdgeS003G037082F00LogArgument / pow2z q11EdgeS003G037082F00LogK) = q11EdgeS003G037082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G037082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G037082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G037082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F00LogArgument = N3.frac (221171231310728199702308841530631309510459001) (27818825840013550286627689322685000025000000) := rfl
  have hInt10 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (222550606720108402293021514581480000200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (221171231310728199702308841530631309510459001 : Int) * 1 * (222550606720108402293021514581480000200000000 : Int) = (221171231310728199702308841530631309510459001 : Int) * 27818825840013550286627689322685000025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082F00LogArgument / pow2z q11EdgeS003G037082F00LogK) = N3.frac (221171231310728199702308841530631309510459001) (222550606720108402293021514581480000200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (222550606720108402293021514581480000200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1092696821363 : Int) * 222550606720108402293021514581480000200000000 ≤ (221171231310728199702308841530631309510459001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 211422706218523476666110998058641613820811776 rfl
  have hInt18 : (221171231310728199702308841530631309510459001 : Int) * 1099511627776 < ((1092696821363 : Int)+1) * 222550606720108402293021514581480000200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11127900501584925626910516522838386379188223 rfl
  have hBridge19 : (rdn (q11EdgeS003G037082F00LogArgument / pow2z q11EdgeS003G037082F00LogK)) = N3.frac (1092696821363) 1099511627776 := root129_rdn_cert (1092696821363 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G037082F00LogDown = N3.frac (1092696821363) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1092696821363 : Int) * 1099511627776 = (1092696821363 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G037082F00LogArgument / pow2z q11EdgeS003G037082F00LogK)) = q11EdgeS003G037082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G037082F00LogUp_exact : rup (q11EdgeS003G037082F00LogArgument / pow2z q11EdgeS003G037082F00LogK) = q11EdgeS003G037082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G037082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G037082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G037082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F00LogArgument = N3.frac (221171231310728199702308841530631309510459001) (27818825840013550286627689322685000025000000) := rfl
  have hInt10 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (222550606720108402293021514581480000200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (221171231310728199702308841530631309510459001 : Int) * 1 * (222550606720108402293021514581480000200000000 : Int) = (221171231310728199702308841530631309510459001 : Int) * 27818825840013550286627689322685000025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082F00LogArgument / pow2z q11EdgeS003G037082F00LogK) = N3.frac (221171231310728199702308841530631309510459001) (222550606720108402293021514581480000200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (222550606720108402293021514581480000200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1092696821364 : Int)-1) * 222550606720108402293021514581480000200000000 < (221171231310728199702308841530631309510459001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211422706218523476666110998058641613820811775 rfl
  have hInt18 : (221171231310728199702308841530631309510459001 : Int) * 1099511627776 ≤ (1092696821364 : Int) * 222550606720108402293021514581480000200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11127900501584925626910516522838386379188224 rfl
  have hBridge19 : (rup (q11EdgeS003G037082F00LogArgument / pow2z q11EdgeS003G037082F00LogK)) = N3.frac (1092696821364) 1099511627776 := root129_rup_cert (1092696821364 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G037082F00LogUp = N3.frac (273174205341) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1092696821364 : Int) * 274877906944 = (273174205341 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G037082F00LogArgument / pow2z q11EdgeS003G037082F00LogK)) = q11EdgeS003G037082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G037082F00LogY_exact : logCoordinate q11EdgeS003G037082F00LogDown = q11EdgeS003G037082F00LogY := by
  have hBridge1 : q11EdgeS003G037082F00LogDown = N3.frac (1092696821363) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1092696821363 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-6814806413 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G037082F00LogDown - (1 : Rat)) = N3.frac (-6814806413) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1092696821363 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2192208449139 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G037082F00LogDown + (1 : Rat)) = N3.frac (2192208449139) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2192208449139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2192208449139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-6814806413 : Int) * 1099511627776 * (2192208449139 : Int) = (-6814806413 : Int) * 1099511627776 * (2192208449139 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G037082F00LogDown - (1 : Rat)) / (q11EdgeS003G037082F00LogDown + (1 : Rat))) = N3.frac (-6814806413) (2192208449139) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G037082F00LogDown = ((q11EdgeS003G037082F00LogDown - (1 : Rat)) / (q11EdgeS003G037082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G037082F00LogDown = N3.frac (-6814806413) (2192208449139) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G037082F00LogY = N3.frac (-6814806413) (2192208449139) := rfl
  have hInt23 : (2192208449139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2192208449139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-6814806413 : Int) * 2192208449139 = (-6814806413 : Int) * 2192208449139 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G037082F00LogDown = q11EdgeS003G037082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G037082F00LogH0 : Rat := ((986916934480830967324065915589657727639359319024160851992457560687151784894297241599838931853657370619368634359404557755073132 : Rat) / 986913755383548189337594283121826711934303686513336890981814699452309260852192546787054108595185349482142102421032569909581385)
def q11EdgeS003G037082F00LogH1 : Rat := ((68453675380553586837537294313564291731360372421835564793440468770909762379663243594294075352719869163 : Rat) / 205359835412175022817812378020651219772225076895468361652395745331815182908677071338414272119444897185)
def q11EdgeS003G037082F00LogH2 : Rat := ((8546431311838315320979736903409610584318978952612350623994385193804235090272 : Rat) / 42731861594254389921195964298291983928427891230140795084415959381772174876985)
def q11EdgeS003G037082F00LogH3 : Rat := ((254052421336144461896753464871083969452236267028775 : Rat) / 1778353582769044090693906170591561190724673484928157)
def q11EdgeS003G037082F00LogH4 : Rat := ((5873774967057626115732628 : Rat) / 52863556729240615048254531)
def q11EdgeS003G037082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G037082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G037082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G037082F00LogP1 : Rat := ((46441586446665926569 : Rat) / 4805777884476419549841321)
def q11EdgeS003G037082F00LogP2 : Rat := ((2156820951683144283558246825743300111761 : Rat) / 23095501074922650528492287929760534944476279025041)
def q11EdgeS003G037082F00LogP3 : Rat := ((100166186677573018822262727481844476765992319509568319278009 : Rat) / 110991848296764649145963543631927230982929587610755311907573920472135519161)
def q11EdgeS003G037082F00LogP4 : Rat := ((4651876617619384208135309277343102002184037521680046905103941873793915090521121 : Rat) / 533402169901753306020291890962730440966818381546671069227001935926792682879680704775102005505051681)
def q11EdgeS003G037082F00LogP5 : Rat := ((216040530076394526662785823742291789231040620716542944110099131898434266265611568999634020529563849 : Rat) / 2563412351645579712565179956160588862167022562372303612939778440135868210005694926719621061286195712940628837457227454310601)
def q11EdgeS003G037082F00LogP6 : Rat := ((10033264953526406522969734439541891339315927964944325630013913140003088141977984066160488261616911237556918671031004081 : Rat) / 12319190388332017747633487879399310943391918627562846111144742298030442055335597361248054807919359128657235704491845813808196157279710693426998143921)
theorem q11EdgeS003G037082F00LogH6_exact : hsum (q11EdgeS003G037082F00LogY ^ 2) 6 0 = q11EdgeS003G037082F00LogH6 := by
  have hBridge1 : q11EdgeS003G037082F00LogY = N3.frac (-6814806413) (2192208449139) := rfl
  have hInt2 : (2192208449139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2192208449139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4805777884476419549841321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6814806413 : Int) * (-6814806413 : Int) * (4805777884476419549841321 : Int) = (46441586446665926569 : Int) * 2192208449139 * 2192208449139 := rfl
  have hBridge6 : (q11EdgeS003G037082F00LogY * q11EdgeS003G037082F00LogY) = N3.frac (46441586446665926569) (4805777884476419549841321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F00LogY ^ 2) = (q11EdgeS003G037082F00LogY * q11EdgeS003G037082F00LogY) := pow_two q11EdgeS003G037082F00LogY
  have hBridge8 : (q11EdgeS003G037082F00LogY ^ 2) = N3.frac (46441586446665926569) (4805777884476419549841321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G037082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G037082F00LogH5_exact : hsum (q11EdgeS003G037082F00LogY ^ 2) 5 1 = q11EdgeS003G037082F00LogH5 := by
  have hBridge1 : q11EdgeS003G037082F00LogY = N3.frac (-6814806413) (2192208449139) := rfl
  have hInt2 : (2192208449139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2192208449139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4805777884476419549841321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6814806413 : Int) * (-6814806413 : Int) * (4805777884476419549841321 : Int) = (46441586446665926569 : Int) * 2192208449139 * 2192208449139 := rfl
  have hBridge6 : (q11EdgeS003G037082F00LogY * q11EdgeS003G037082F00LogY) = N3.frac (46441586446665926569) (4805777884476419549841321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F00LogY ^ 2) = (q11EdgeS003G037082F00LogY * q11EdgeS003G037082F00LogY) := pow_two q11EdgeS003G037082F00LogY
  have hBridge8 : (q11EdgeS003G037082F00LogY ^ 2) = N3.frac (46441586446665926569) (4805777884476419549841321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4805777884476419549841321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46441586446665926569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4805777884476419549841321 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G037082F00LogY ^ 2) * q11EdgeS003G037082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G037082F00LogY ^ 2) * q11EdgeS003G037082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G037082F00LogY ^ 2) * q11EdgeS003G037082F00LogH6)) = q11EdgeS003G037082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082F00LogY ^ 2) 5 0 q11EdgeS003G037082F00LogH6 q11EdgeS003G037082F00LogH5 q11EdgeS003G037082F00LogH6_exact hBridge32
theorem q11EdgeS003G037082F00LogH4_exact : hsum (q11EdgeS003G037082F00LogY ^ 2) 4 2 = q11EdgeS003G037082F00LogH4 := by
  have hBridge1 : q11EdgeS003G037082F00LogY = N3.frac (-6814806413) (2192208449139) := rfl
  have hInt2 : (2192208449139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2192208449139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4805777884476419549841321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6814806413 : Int) * (-6814806413 : Int) * (4805777884476419549841321 : Int) = (46441586446665926569 : Int) * 2192208449139 * 2192208449139 := rfl
  have hBridge6 : (q11EdgeS003G037082F00LogY * q11EdgeS003G037082F00LogY) = N3.frac (46441586446665926569) (4805777884476419549841321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F00LogY ^ 2) = (q11EdgeS003G037082F00LogY * q11EdgeS003G037082F00LogY) := pow_two q11EdgeS003G037082F00LogY
  have hBridge8 : (q11EdgeS003G037082F00LogY ^ 2) = N3.frac (46441586446665926569) (4805777884476419549841321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F00LogH4 = N3.frac (5873774967057626115732628) (52863556729240615048254531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4805777884476419549841321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52863556729240615048254531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46441586446665926569 : Int) * (1 : Int) * (52863556729240615048254531 : Int) = (46441586446665926569 : Int) * 4805777884476419549841321 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G037082F00LogY ^ 2) * q11EdgeS003G037082F00LogH5) = N3.frac (46441586446665926569) (52863556729240615048254531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52863556729240615048254531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52863556729240615048254531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52863556729240615048254531 + (46441586446665926569 : Int) * 9) * (52863556729240615048254531 : Int) = (5873774967057626115732628 : Int) * 9 * 52863556729240615048254531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G037082F00LogY ^ 2) * q11EdgeS003G037082F00LogH5)) = N3.frac (5873774967057626115732628) (52863556729240615048254531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52863556729240615048254531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52863556729240615048254531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5873774967057626115732628 : Int) * 52863556729240615048254531 = (5873774967057626115732628 : Int) * 52863556729240615048254531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G037082F00LogY ^ 2) * q11EdgeS003G037082F00LogH5)) = q11EdgeS003G037082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082F00LogY ^ 2) 4 1 q11EdgeS003G037082F00LogH5 q11EdgeS003G037082F00LogH4 q11EdgeS003G037082F00LogH5_exact hBridge32
theorem q11EdgeS003G037082F00LogH3_exact : hsum (q11EdgeS003G037082F00LogY ^ 2) 3 3 = q11EdgeS003G037082F00LogH3 := by
  have hBridge1 : q11EdgeS003G037082F00LogY = N3.frac (-6814806413) (2192208449139) := rfl
  have hInt2 : (2192208449139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2192208449139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4805777884476419549841321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6814806413 : Int) * (-6814806413 : Int) * (4805777884476419549841321 : Int) = (46441586446665926569 : Int) * 2192208449139 * 2192208449139 := rfl
  have hBridge6 : (q11EdgeS003G037082F00LogY * q11EdgeS003G037082F00LogY) = N3.frac (46441586446665926569) (4805777884476419549841321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F00LogY ^ 2) = (q11EdgeS003G037082F00LogY * q11EdgeS003G037082F00LogY) := pow_two q11EdgeS003G037082F00LogY
  have hBridge8 : (q11EdgeS003G037082F00LogY ^ 2) = N3.frac (46441586446665926569) (4805777884476419549841321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F00LogH3 = N3.frac (254052421336144461896753464871083969452236267028775) (1778353582769044090693906170591561190724673484928157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082F00LogH4 = N3.frac (5873774967057626115732628) (52863556729240615048254531) := rfl
  have hInt19 : (4805777884476419549841321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (52863556729240615048254531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (254050511824149155813415167227365884389239069275451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46441586446665926569 : Int) * (5873774967057626115732628 : Int) * (254050511824149155813415167227365884389239069275451 : Int) = (272787427900869048328234816869294713885393332 : Int) * 4805777884476419549841321 * 52863556729240615048254531 := rfl
  have hBridge23 : ((q11EdgeS003G037082F00LogY ^ 2) * q11EdgeS003G037082F00LogH4) = N3.frac (272787427900869048328234816869294713885393332) (254050511824149155813415167227365884389239069275451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (254050511824149155813415167227365884389239069275451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1778353582769044090693906170591561190724673484928157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 254050511824149155813415167227365884389239069275451 + (272787427900869048328234816869294713885393332 : Int) * 7) * (1778353582769044090693906170591561190724673484928157 : Int) = (254052421336144461896753464871083969452236267028775 : Int) * 7 * 254050511824149155813415167227365884389239069275451 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G037082F00LogY ^ 2) * q11EdgeS003G037082F00LogH4)) = N3.frac (254052421336144461896753464871083969452236267028775) (1778353582769044090693906170591561190724673484928157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1778353582769044090693906170591561190724673484928157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1778353582769044090693906170591561190724673484928157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (254052421336144461896753464871083969452236267028775 : Int) * 1778353582769044090693906170591561190724673484928157 = (254052421336144461896753464871083969452236267028775 : Int) * 1778353582769044090693906170591561190724673484928157 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G037082F00LogY ^ 2) * q11EdgeS003G037082F00LogH4)) = q11EdgeS003G037082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082F00LogY ^ 2) 3 2 q11EdgeS003G037082F00LogH4 q11EdgeS003G037082F00LogH3 q11EdgeS003G037082F00LogH4_exact hBridge32
theorem q11EdgeS003G037082F00LogH2_exact : hsum (q11EdgeS003G037082F00LogY ^ 2) 2 4 = q11EdgeS003G037082F00LogH2 := by
  have hBridge1 : q11EdgeS003G037082F00LogY = N3.frac (-6814806413) (2192208449139) := rfl
  have hInt2 : (2192208449139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2192208449139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4805777884476419549841321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6814806413 : Int) * (-6814806413 : Int) * (4805777884476419549841321 : Int) = (46441586446665926569 : Int) * 2192208449139 * 2192208449139 := rfl
  have hBridge6 : (q11EdgeS003G037082F00LogY * q11EdgeS003G037082F00LogY) = N3.frac (46441586446665926569) (4805777884476419549841321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F00LogY ^ 2) = (q11EdgeS003G037082F00LogY * q11EdgeS003G037082F00LogY) := pow_two q11EdgeS003G037082F00LogY
  have hBridge8 : (q11EdgeS003G037082F00LogY ^ 2) = N3.frac (46441586446665926569) (4805777884476419549841321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F00LogH2 = N3.frac (8546431311838315320979736903409610584318978952612350623994385193804235090272) (42731861594254389921195964298291983928427891230140795084415959381772174876985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082F00LogH3 = N3.frac (254052421336144461896753464871083969452236267028775) (1778353582769044090693906170591561190724673484928157) := rfl
  have hInt19 : (4805777884476419549841321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1778353582769044090693906170591561190724673484928157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8546372318850877984239192859658396785685578246028159016883191876354434975397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46441586446665926569 : Int) * (254052421336144461896753464871083969452236267028775 : Int) * (8546372318850877984239192859658396785685578246028159016883191876354434975397 : Int) = (11798597487467348108808750242759726680141316838321422238663489960022975 : Int) * 4805777884476419549841321 * 1778353582769044090693906170591561190724673484928157 := rfl
  have hBridge23 : ((q11EdgeS003G037082F00LogY ^ 2) * q11EdgeS003G037082F00LogH3) = N3.frac (11798597487467348108808750242759726680141316838321422238663489960022975) (8546372318850877984239192859658396785685578246028159016883191876354434975397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8546372318850877984239192859658396785685578246028159016883191876354434975397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42731861594254389921195964298291983928427891230140795084415959381772174876985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8546372318850877984239192859658396785685578246028159016883191876354434975397 + (11798597487467348108808750242759726680141316838321422238663489960022975 : Int) * 5) * (42731861594254389921195964298291983928427891230140795084415959381772174876985 : Int) = (8546431311838315320979736903409610584318978952612350623994385193804235090272 : Int) * 5 * 8546372318850877984239192859658396785685578246028159016883191876354434975397 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G037082F00LogY ^ 2) * q11EdgeS003G037082F00LogH3)) = N3.frac (8546431311838315320979736903409610584318978952612350623994385193804235090272) (42731861594254389921195964298291983928427891230140795084415959381772174876985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42731861594254389921195964298291983928427891230140795084415959381772174876985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42731861594254389921195964298291983928427891230140795084415959381772174876985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8546431311838315320979736903409610584318978952612350623994385193804235090272 : Int) * 42731861594254389921195964298291983928427891230140795084415959381772174876985 = (8546431311838315320979736903409610584318978952612350623994385193804235090272 : Int) * 42731861594254389921195964298291983928427891230140795084415959381772174876985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G037082F00LogY ^ 2) * q11EdgeS003G037082F00LogH3)) = q11EdgeS003G037082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082F00LogY ^ 2) 2 3 q11EdgeS003G037082F00LogH3 q11EdgeS003G037082F00LogH2 q11EdgeS003G037082F00LogH3_exact hBridge32
theorem q11EdgeS003G037082F00LogH1_exact : hsum (q11EdgeS003G037082F00LogY ^ 2) 1 5 = q11EdgeS003G037082F00LogH1 := by
  have hBridge1 : q11EdgeS003G037082F00LogY = N3.frac (-6814806413) (2192208449139) := rfl
  have hInt2 : (2192208449139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2192208449139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4805777884476419549841321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6814806413 : Int) * (-6814806413 : Int) * (4805777884476419549841321 : Int) = (46441586446665926569 : Int) * 2192208449139 * 2192208449139 := rfl
  have hBridge6 : (q11EdgeS003G037082F00LogY * q11EdgeS003G037082F00LogY) = N3.frac (46441586446665926569) (4805777884476419549841321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F00LogY ^ 2) = (q11EdgeS003G037082F00LogY * q11EdgeS003G037082F00LogY) := pow_two q11EdgeS003G037082F00LogY
  have hBridge8 : (q11EdgeS003G037082F00LogY ^ 2) = N3.frac (46441586446665926569) (4805777884476419549841321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F00LogH1 = N3.frac (68453675380553586837537294313564291731360372421835564793440468770909762379663243594294075352719869163) (205359835412175022817812378020651219772225076895468361652395745331815182908677071338414272119444897185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082F00LogH2 = N3.frac (8546431311838315320979736903409610584318978952612350623994385193804235090272) (42731861594254389921195964298291983928427891230140795084415959381772174876985) := rfl
  have hInt19 : (4805777884476419549841321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42731861594254389921195964298291983928427891230140795084415959381772174876985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (205359835412175022817812378020651219772225076895468361652395745331815182908677071338414272119444897185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46441586446665926569 : Int) * (8546431311838315320979736903409610584318978952612350623994385193804235090272 : Int) * (205359835412175022817812378020651219772225076895468361652395745331815182908677071338414272119444897185 : Int) = (396909828579231599834973347218473952013456679444242641886993638034743437553148155984646238236768 : Int) * 4805777884476419549841321 * 42731861594254389921195964298291983928427891230140795084415959381772174876985 := rfl
  have hBridge23 : ((q11EdgeS003G037082F00LogY ^ 2) * q11EdgeS003G037082F00LogH2) = N3.frac (396909828579231599834973347218473952013456679444242641886993638034743437553148155984646238236768) (205359835412175022817812378020651219772225076895468361652395745331815182908677071338414272119444897185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (205359835412175022817812378020651219772225076895468361652395745331815182908677071338414272119444897185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (205359835412175022817812378020651219772225076895468361652395745331815182908677071338414272119444897185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 205359835412175022817812378020651219772225076895468361652395745331815182908677071338414272119444897185 + (396909828579231599834973347218473952013456679444242641886993638034743437553148155984646238236768 : Int) * 3) * (205359835412175022817812378020651219772225076895468361652395745331815182908677071338414272119444897185 : Int) = (68453675380553586837537294313564291731360372421835564793440468770909762379663243594294075352719869163 : Int) * 3 * 205359835412175022817812378020651219772225076895468361652395745331815182908677071338414272119444897185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G037082F00LogY ^ 2) * q11EdgeS003G037082F00LogH2)) = N3.frac (68453675380553586837537294313564291731360372421835564793440468770909762379663243594294075352719869163) (205359835412175022817812378020651219772225076895468361652395745331815182908677071338414272119444897185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (205359835412175022817812378020651219772225076895468361652395745331815182908677071338414272119444897185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (205359835412175022817812378020651219772225076895468361652395745331815182908677071338414272119444897185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68453675380553586837537294313564291731360372421835564793440468770909762379663243594294075352719869163 : Int) * 205359835412175022817812378020651219772225076895468361652395745331815182908677071338414272119444897185 = (68453675380553586837537294313564291731360372421835564793440468770909762379663243594294075352719869163 : Int) * 205359835412175022817812378020651219772225076895468361652395745331815182908677071338414272119444897185 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G037082F00LogY ^ 2) * q11EdgeS003G037082F00LogH2)) = q11EdgeS003G037082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082F00LogY ^ 2) 1 4 q11EdgeS003G037082F00LogH2 q11EdgeS003G037082F00LogH1 q11EdgeS003G037082F00LogH2_exact hBridge32
theorem q11EdgeS003G037082F00LogH0_exact : hsum (q11EdgeS003G037082F00LogY ^ 2) 0 6 = q11EdgeS003G037082F00LogH0 := by
  have hBridge1 : q11EdgeS003G037082F00LogY = N3.frac (-6814806413) (2192208449139) := rfl
  have hInt2 : (2192208449139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2192208449139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4805777884476419549841321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6814806413 : Int) * (-6814806413 : Int) * (4805777884476419549841321 : Int) = (46441586446665926569 : Int) * 2192208449139 * 2192208449139 := rfl
  have hBridge6 : (q11EdgeS003G037082F00LogY * q11EdgeS003G037082F00LogY) = N3.frac (46441586446665926569) (4805777884476419549841321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F00LogY ^ 2) = (q11EdgeS003G037082F00LogY * q11EdgeS003G037082F00LogY) := pow_two q11EdgeS003G037082F00LogY
  have hBridge8 : (q11EdgeS003G037082F00LogY ^ 2) = N3.frac (46441586446665926569) (4805777884476419549841321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F00LogH0 = N3.frac (986916934480830967324065915589657727639359319024160851992457560687151784894297241599838931853657370619368634359404557755073132) (986913755383548189337594283121826711934303686513336890981814699452309260852192546787054108595185349482142102421032569909581385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082F00LogH1 = N3.frac (68453675380553586837537294313564291731360372421835564793440468770909762379663243594294075352719869163) (205359835412175022817812378020651219772225076895468361652395745331815182908677071338414272119444897185) := rfl
  have hInt19 : (4805777884476419549841321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (205359835412175022817812378020651219772225076895468361652395745331815182908677071338414272119444897185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (986913755383548189337594283121826711934303686513336890981814699452309260852192546787054108595185349482142102421032569909581385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46441586446665926569 : Int) * (68453675380553586837537294313564291731360372421835564793440468770909762379663243594294075352719869163 : Int) * (986913755383548189337594283121826711934303686513336890981814699452309260852192546787054108595185349482142102421032569909581385 : Int) = (3179097282777986471632467831015705055632510823961010642861234842524042104694812784823258472021137226531938371987845491747 : Int) * 4805777884476419549841321 * 205359835412175022817812378020651219772225076895468361652395745331815182908677071338414272119444897185 := rfl
  have hBridge23 : ((q11EdgeS003G037082F00LogY ^ 2) * q11EdgeS003G037082F00LogH1) = N3.frac (3179097282777986471632467831015705055632510823961010642861234842524042104694812784823258472021137226531938371987845491747) (986913755383548189337594283121826711934303686513336890981814699452309260852192546787054108595185349482142102421032569909581385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (986913755383548189337594283121826711934303686513336890981814699452309260852192546787054108595185349482142102421032569909581385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (986913755383548189337594283121826711934303686513336890981814699452309260852192546787054108595185349482142102421032569909581385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 986913755383548189337594283121826711934303686513336890981814699452309260852192546787054108595185349482142102421032569909581385 + (3179097282777986471632467831015705055632510823961010642861234842524042104694812784823258472021137226531938371987845491747 : Int) * 1) * (986913755383548189337594283121826711934303686513336890981814699452309260852192546787054108595185349482142102421032569909581385 : Int) = (986916934480830967324065915589657727639359319024160851992457560687151784894297241599838931853657370619368634359404557755073132 : Int) * 1 * 986913755383548189337594283121826711934303686513336890981814699452309260852192546787054108595185349482142102421032569909581385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G037082F00LogY ^ 2) * q11EdgeS003G037082F00LogH1)) = N3.frac (986916934480830967324065915589657727639359319024160851992457560687151784894297241599838931853657370619368634359404557755073132) (986913755383548189337594283121826711934303686513336890981814699452309260852192546787054108595185349482142102421032569909581385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (986913755383548189337594283121826711934303686513336890981814699452309260852192546787054108595185349482142102421032569909581385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (986913755383548189337594283121826711934303686513336890981814699452309260852192546787054108595185349482142102421032569909581385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (986916934480830967324065915589657727639359319024160851992457560687151784894297241599838931853657370619368634359404557755073132 : Int) * 986913755383548189337594283121826711934303686513336890981814699452309260852192546787054108595185349482142102421032569909581385 = (986916934480830967324065915589657727639359319024160851992457560687151784894297241599838931853657370619368634359404557755073132 : Int) * 986913755383548189337594283121826711934303686513336890981814699452309260852192546787054108595185349482142102421032569909581385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G037082F00LogY ^ 2) * q11EdgeS003G037082F00LogH1)) = q11EdgeS003G037082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082F00LogY ^ 2) 0 5 q11EdgeS003G037082F00LogH1 q11EdgeS003G037082F00LogH0 q11EdgeS003G037082F00LogH1_exact hBridge32
theorem q11EdgeS003G037082F00LogP0_exact : (q11EdgeS003G037082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G037082F00LogP0 := by
  have hBridge1 : q11EdgeS003G037082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G037082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G037082F00LogP1_exact : (q11EdgeS003G037082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G037082F00LogP1 := by
  have hBridge1 : q11EdgeS003G037082F00LogP1 = N3.frac (46441586446665926569) (4805777884476419549841321) := rfl
  have hBridge2 : q11EdgeS003G037082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G037082F00LogY = N3.frac (-6814806413) (2192208449139) := rfl
  have hInt4 : (2192208449139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2192208449139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4805777884476419549841321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6814806413 : Int) * (-6814806413 : Int) * (4805777884476419549841321 : Int) = (46441586446665926569 : Int) * 2192208449139 * 2192208449139 := rfl
  have hBridge8 : (q11EdgeS003G037082F00LogY * q11EdgeS003G037082F00LogY) = N3.frac (46441586446665926569) (4805777884476419549841321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F00LogY ^ 2) = (q11EdgeS003G037082F00LogY * q11EdgeS003G037082F00LogY) := pow_two q11EdgeS003G037082F00LogY
  have hBridge10 : (q11EdgeS003G037082F00LogY ^ 2) = N3.frac (46441586446665926569) (4805777884476419549841321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4805777884476419549841321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4805777884476419549841321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (46441586446665926569 : Int) * (4805777884476419549841321 : Int) = (46441586446665926569 : Int) * 1 * 4805777884476419549841321 := rfl
  have hBridge15 : (q11EdgeS003G037082F00LogP0 * (q11EdgeS003G037082F00LogY ^ 2)) = N3.frac (46441586446665926569) (4805777884476419549841321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4805777884476419549841321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4805777884476419549841321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46441586446665926569 : Int) * 4805777884476419549841321 = (46441586446665926569 : Int) * 4805777884476419549841321 := rfl
  have hBridge19 : (q11EdgeS003G037082F00LogP0 * (q11EdgeS003G037082F00LogY ^ 2)) = q11EdgeS003G037082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F00LogY ^ 2) 0 q11EdgeS003G037082F00LogP0 q11EdgeS003G037082F00LogP1 q11EdgeS003G037082F00LogP0_exact hBridge19
theorem q11EdgeS003G037082F00LogP2_exact : (q11EdgeS003G037082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G037082F00LogP2 := by
  have hBridge1 : q11EdgeS003G037082F00LogP2 = N3.frac (2156820951683144283558246825743300111761) (23095501074922650528492287929760534944476279025041) := rfl
  have hBridge2 : q11EdgeS003G037082F00LogP1 = N3.frac (46441586446665926569) (4805777884476419549841321) := rfl
  have hBridge3 : q11EdgeS003G037082F00LogY = N3.frac (-6814806413) (2192208449139) := rfl
  have hInt4 : (2192208449139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2192208449139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4805777884476419549841321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6814806413 : Int) * (-6814806413 : Int) * (4805777884476419549841321 : Int) = (46441586446665926569 : Int) * 2192208449139 * 2192208449139 := rfl
  have hBridge8 : (q11EdgeS003G037082F00LogY * q11EdgeS003G037082F00LogY) = N3.frac (46441586446665926569) (4805777884476419549841321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F00LogY ^ 2) = (q11EdgeS003G037082F00LogY * q11EdgeS003G037082F00LogY) := pow_two q11EdgeS003G037082F00LogY
  have hBridge10 : (q11EdgeS003G037082F00LogY ^ 2) = N3.frac (46441586446665926569) (4805777884476419549841321) := hBridge9.trans hBridge8
  have hInt11 : (4805777884476419549841321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4805777884476419549841321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23095501074922650528492287929760534944476279025041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46441586446665926569 : Int) * (46441586446665926569 : Int) * (23095501074922650528492287929760534944476279025041 : Int) = (2156820951683144283558246825743300111761 : Int) * 4805777884476419549841321 * 4805777884476419549841321 := rfl
  have hBridge15 : (q11EdgeS003G037082F00LogP1 * (q11EdgeS003G037082F00LogY ^ 2)) = N3.frac (2156820951683144283558246825743300111761) (23095501074922650528492287929760534944476279025041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23095501074922650528492287929760534944476279025041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23095501074922650528492287929760534944476279025041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2156820951683144283558246825743300111761 : Int) * 23095501074922650528492287929760534944476279025041 = (2156820951683144283558246825743300111761 : Int) * 23095501074922650528492287929760534944476279025041 := rfl
  have hBridge19 : (q11EdgeS003G037082F00LogP1 * (q11EdgeS003G037082F00LogY ^ 2)) = q11EdgeS003G037082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F00LogY ^ 2) 1 q11EdgeS003G037082F00LogP1 q11EdgeS003G037082F00LogP2 q11EdgeS003G037082F00LogP1_exact hBridge19
theorem q11EdgeS003G037082F00LogP3_exact : (q11EdgeS003G037082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G037082F00LogP3 := by
  have hBridge1 : q11EdgeS003G037082F00LogP3 = N3.frac (100166186677573018822262727481844476765992319509568319278009) (110991848296764649145963543631927230982929587610755311907573920472135519161) := rfl
  have hBridge2 : q11EdgeS003G037082F00LogP2 = N3.frac (2156820951683144283558246825743300111761) (23095501074922650528492287929760534944476279025041) := rfl
  have hBridge3 : q11EdgeS003G037082F00LogY = N3.frac (-6814806413) (2192208449139) := rfl
  have hInt4 : (2192208449139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2192208449139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4805777884476419549841321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6814806413 : Int) * (-6814806413 : Int) * (4805777884476419549841321 : Int) = (46441586446665926569 : Int) * 2192208449139 * 2192208449139 := rfl
  have hBridge8 : (q11EdgeS003G037082F00LogY * q11EdgeS003G037082F00LogY) = N3.frac (46441586446665926569) (4805777884476419549841321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F00LogY ^ 2) = (q11EdgeS003G037082F00LogY * q11EdgeS003G037082F00LogY) := pow_two q11EdgeS003G037082F00LogY
  have hBridge10 : (q11EdgeS003G037082F00LogY ^ 2) = N3.frac (46441586446665926569) (4805777884476419549841321) := hBridge9.trans hBridge8
  have hInt11 : (23095501074922650528492287929760534944476279025041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4805777884476419549841321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (110991848296764649145963543631927230982929587610755311907573920472135519161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2156820951683144283558246825743300111761 : Int) * (46441586446665926569 : Int) * (110991848296764649145963543631927230982929587610755311907573920472135519161 : Int) = (100166186677573018822262727481844476765992319509568319278009 : Int) * 23095501074922650528492287929760534944476279025041 * 4805777884476419549841321 := rfl
  have hBridge15 : (q11EdgeS003G037082F00LogP2 * (q11EdgeS003G037082F00LogY ^ 2)) = N3.frac (100166186677573018822262727481844476765992319509568319278009) (110991848296764649145963543631927230982929587610755311907573920472135519161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (110991848296764649145963543631927230982929587610755311907573920472135519161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (110991848296764649145963543631927230982929587610755311907573920472135519161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100166186677573018822262727481844476765992319509568319278009 : Int) * 110991848296764649145963543631927230982929587610755311907573920472135519161 = (100166186677573018822262727481844476765992319509568319278009 : Int) * 110991848296764649145963543631927230982929587610755311907573920472135519161 := rfl
  have hBridge19 : (q11EdgeS003G037082F00LogP2 * (q11EdgeS003G037082F00LogY ^ 2)) = q11EdgeS003G037082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F00LogY ^ 2) 2 q11EdgeS003G037082F00LogP2 q11EdgeS003G037082F00LogP3 q11EdgeS003G037082F00LogP2_exact hBridge19
theorem q11EdgeS003G037082F00LogP4_exact : (q11EdgeS003G037082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G037082F00LogP4 := by
  have hBridge1 : q11EdgeS003G037082F00LogP4 = N3.frac (4651876617619384208135309277343102002184037521680046905103941873793915090521121) (533402169901753306020291890962730440966818381546671069227001935926792682879680704775102005505051681) := rfl
  have hBridge2 : q11EdgeS003G037082F00LogP3 = N3.frac (100166186677573018822262727481844476765992319509568319278009) (110991848296764649145963543631927230982929587610755311907573920472135519161) := rfl
  have hBridge3 : q11EdgeS003G037082F00LogY = N3.frac (-6814806413) (2192208449139) := rfl
  have hInt4 : (2192208449139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2192208449139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4805777884476419549841321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6814806413 : Int) * (-6814806413 : Int) * (4805777884476419549841321 : Int) = (46441586446665926569 : Int) * 2192208449139 * 2192208449139 := rfl
  have hBridge8 : (q11EdgeS003G037082F00LogY * q11EdgeS003G037082F00LogY) = N3.frac (46441586446665926569) (4805777884476419549841321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F00LogY ^ 2) = (q11EdgeS003G037082F00LogY * q11EdgeS003G037082F00LogY) := pow_two q11EdgeS003G037082F00LogY
  have hBridge10 : (q11EdgeS003G037082F00LogY ^ 2) = N3.frac (46441586446665926569) (4805777884476419549841321) := hBridge9.trans hBridge8
  have hInt11 : (110991848296764649145963543631927230982929587610755311907573920472135519161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4805777884476419549841321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (533402169901753306020291890962730440966818381546671069227001935926792682879680704775102005505051681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100166186677573018822262727481844476765992319509568319278009 : Int) * (46441586446665926569 : Int) * (533402169901753306020291890962730440966818381546671069227001935926792682879680704775102005505051681 : Int) = (4651876617619384208135309277343102002184037521680046905103941873793915090521121 : Int) * 110991848296764649145963543631927230982929587610755311907573920472135519161 * 4805777884476419549841321 := rfl
  have hBridge15 : (q11EdgeS003G037082F00LogP3 * (q11EdgeS003G037082F00LogY ^ 2)) = N3.frac (4651876617619384208135309277343102002184037521680046905103941873793915090521121) (533402169901753306020291890962730440966818381546671069227001935926792682879680704775102005505051681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (533402169901753306020291890962730440966818381546671069227001935926792682879680704775102005505051681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (533402169901753306020291890962730440966818381546671069227001935926792682879680704775102005505051681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4651876617619384208135309277343102002184037521680046905103941873793915090521121 : Int) * 533402169901753306020291890962730440966818381546671069227001935926792682879680704775102005505051681 = (4651876617619384208135309277343102002184037521680046905103941873793915090521121 : Int) * 533402169901753306020291890962730440966818381546671069227001935926792682879680704775102005505051681 := rfl
  have hBridge19 : (q11EdgeS003G037082F00LogP3 * (q11EdgeS003G037082F00LogY ^ 2)) = q11EdgeS003G037082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F00LogY ^ 2) 3 q11EdgeS003G037082F00LogP3 q11EdgeS003G037082F00LogP4 q11EdgeS003G037082F00LogP3_exact hBridge19
theorem q11EdgeS003G037082F00LogP5_exact : (q11EdgeS003G037082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G037082F00LogP5 := by
  have hBridge1 : q11EdgeS003G037082F00LogP5 = N3.frac (216040530076394526662785823742291789231040620716542944110099131898434266265611568999634020529563849) (2563412351645579712565179956160588862167022562372303612939778440135868210005694926719621061286195712940628837457227454310601) := rfl
  have hBridge2 : q11EdgeS003G037082F00LogP4 = N3.frac (4651876617619384208135309277343102002184037521680046905103941873793915090521121) (533402169901753306020291890962730440966818381546671069227001935926792682879680704775102005505051681) := rfl
  have hBridge3 : q11EdgeS003G037082F00LogY = N3.frac (-6814806413) (2192208449139) := rfl
  have hInt4 : (2192208449139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2192208449139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4805777884476419549841321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6814806413 : Int) * (-6814806413 : Int) * (4805777884476419549841321 : Int) = (46441586446665926569 : Int) * 2192208449139 * 2192208449139 := rfl
  have hBridge8 : (q11EdgeS003G037082F00LogY * q11EdgeS003G037082F00LogY) = N3.frac (46441586446665926569) (4805777884476419549841321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F00LogY ^ 2) = (q11EdgeS003G037082F00LogY * q11EdgeS003G037082F00LogY) := pow_two q11EdgeS003G037082F00LogY
  have hBridge10 : (q11EdgeS003G037082F00LogY ^ 2) = N3.frac (46441586446665926569) (4805777884476419549841321) := hBridge9.trans hBridge8
  have hInt11 : (533402169901753306020291890962730440966818381546671069227001935926792682879680704775102005505051681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4805777884476419549841321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2563412351645579712565179956160588862167022562372303612939778440135868210005694926719621061286195712940628837457227454310601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4651876617619384208135309277343102002184037521680046905103941873793915090521121 : Int) * (46441586446665926569 : Int) * (2563412351645579712565179956160588862167022562372303612939778440135868210005694926719621061286195712940628837457227454310601 : Int) = (216040530076394526662785823742291789231040620716542944110099131898434266265611568999634020529563849 : Int) * 533402169901753306020291890962730440966818381546671069227001935926792682879680704775102005505051681 * 4805777884476419549841321 := rfl
  have hBridge15 : (q11EdgeS003G037082F00LogP4 * (q11EdgeS003G037082F00LogY ^ 2)) = N3.frac (216040530076394526662785823742291789231040620716542944110099131898434266265611568999634020529563849) (2563412351645579712565179956160588862167022562372303612939778440135868210005694926719621061286195712940628837457227454310601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2563412351645579712565179956160588862167022562372303612939778440135868210005694926719621061286195712940628837457227454310601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2563412351645579712565179956160588862167022562372303612939778440135868210005694926719621061286195712940628837457227454310601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (216040530076394526662785823742291789231040620716542944110099131898434266265611568999634020529563849 : Int) * 2563412351645579712565179956160588862167022562372303612939778440135868210005694926719621061286195712940628837457227454310601 = (216040530076394526662785823742291789231040620716542944110099131898434266265611568999634020529563849 : Int) * 2563412351645579712565179956160588862167022562372303612939778440135868210005694926719621061286195712940628837457227454310601 := rfl
  have hBridge19 : (q11EdgeS003G037082F00LogP4 * (q11EdgeS003G037082F00LogY ^ 2)) = q11EdgeS003G037082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F00LogY ^ 2) 4 q11EdgeS003G037082F00LogP4 q11EdgeS003G037082F00LogP5 q11EdgeS003G037082F00LogP4_exact hBridge19
theorem q11EdgeS003G037082F00LogP6_exact : (q11EdgeS003G037082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G037082F00LogP6 := by
  have hBridge1 : q11EdgeS003G037082F00LogP6 = N3.frac (10033264953526406522969734439541891339315927964944325630013913140003088141977984066160488261616911237556918671031004081) (12319190388332017747633487879399310943391918627562846111144742298030442055335597361248054807919359128657235704491845813808196157279710693426998143921) := rfl
  have hBridge2 : q11EdgeS003G037082F00LogP5 = N3.frac (216040530076394526662785823742291789231040620716542944110099131898434266265611568999634020529563849) (2563412351645579712565179956160588862167022562372303612939778440135868210005694926719621061286195712940628837457227454310601) := rfl
  have hBridge3 : q11EdgeS003G037082F00LogY = N3.frac (-6814806413) (2192208449139) := rfl
  have hInt4 : (2192208449139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2192208449139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4805777884476419549841321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6814806413 : Int) * (-6814806413 : Int) * (4805777884476419549841321 : Int) = (46441586446665926569 : Int) * 2192208449139 * 2192208449139 := rfl
  have hBridge8 : (q11EdgeS003G037082F00LogY * q11EdgeS003G037082F00LogY) = N3.frac (46441586446665926569) (4805777884476419549841321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F00LogY ^ 2) = (q11EdgeS003G037082F00LogY * q11EdgeS003G037082F00LogY) := pow_two q11EdgeS003G037082F00LogY
  have hBridge10 : (q11EdgeS003G037082F00LogY ^ 2) = N3.frac (46441586446665926569) (4805777884476419549841321) := hBridge9.trans hBridge8
  have hInt11 : (2563412351645579712565179956160588862167022562372303612939778440135868210005694926719621061286195712940628837457227454310601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4805777884476419549841321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12319190388332017747633487879399310943391918627562846111144742298030442055335597361248054807919359128657235704491845813808196157279710693426998143921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (216040530076394526662785823742291789231040620716542944110099131898434266265611568999634020529563849 : Int) * (46441586446665926569 : Int) * (12319190388332017747633487879399310943391918627562846111144742298030442055335597361248054807919359128657235704491845813808196157279710693426998143921 : Int) = (10033264953526406522969734439541891339315927964944325630013913140003088141977984066160488261616911237556918671031004081 : Int) * 2563412351645579712565179956160588862167022562372303612939778440135868210005694926719621061286195712940628837457227454310601 * 4805777884476419549841321 := rfl
  have hBridge15 : (q11EdgeS003G037082F00LogP5 * (q11EdgeS003G037082F00LogY ^ 2)) = N3.frac (10033264953526406522969734439541891339315927964944325630013913140003088141977984066160488261616911237556918671031004081) (12319190388332017747633487879399310943391918627562846111144742298030442055335597361248054807919359128657235704491845813808196157279710693426998143921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12319190388332017747633487879399310943391918627562846111144742298030442055335597361248054807919359128657235704491845813808196157279710693426998143921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12319190388332017747633487879399310943391918627562846111144742298030442055335597361248054807919359128657235704491845813808196157279710693426998143921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10033264953526406522969734439541891339315927964944325630013913140003088141977984066160488261616911237556918671031004081 : Int) * 12319190388332017747633487879399310943391918627562846111144742298030442055335597361248054807919359128657235704491845813808196157279710693426998143921 = (10033264953526406522969734439541891339315927964944325630013913140003088141977984066160488261616911237556918671031004081 : Int) * 12319190388332017747633487879399310943391918627562846111144742298030442055335597361248054807919359128657235704491845813808196157279710693426998143921 := rfl
  have hBridge19 : (q11EdgeS003G037082F00LogP5 * (q11EdgeS003G037082F00LogY ^ 2)) = q11EdgeS003G037082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F00LogY ^ 2) 5 q11EdgeS003G037082F00LogP5 q11EdgeS003G037082F00LogP6 q11EdgeS003G037082F00LogP5_exact hBridge19
def q11EdgeS003G037082F00LogPositive : QI := ⟨((2279534141083 : Rat) / 1099511627776), ((2279534141085 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G037082F00LogPositive_exact : logPos q11EdgeS003G037082F00LogArgument q11EdgeS003G037082F00LogK = q11EdgeS003G037082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G037082F00LogArgument q11EdgeS003G037082F00LogK q11EdgeS003G037082F00LogDown q11EdgeS003G037082F00LogUp q11EdgeS003G037082F00LogY q11EdgeS003G037082F00LogH0 q11EdgeS003G037082F00LogP6 q11EdgeS003G037082F00LogPositive
    q11EdgeS003G037082F00LogDown_exact q11EdgeS003G037082F00LogUp_exact q11EdgeS003G037082F00LogY_exact q11EdgeS003G037082F00LogH0_exact q11EdgeS003G037082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082F00LogDown = N3.frac (1092696821363) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G037082F00LogUp = N3.frac (273174205341) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G037082F00LogY = N3.frac (-6814806413) (2192208449139) := rfl
  have hBridge7 : q11EdgeS003G037082F00LogH0 = N3.frac (986916934480830967324065915589657727639359319024160851992457560687151784894297241599838931853657370619368634359404557755073132) (986913755383548189337594283121826711934303686513336890981814699452309260852192546787054108595185349482142102421032569909581385) := rfl
  have hBridge8 : q11EdgeS003G037082F00LogP6 = N3.frac (10033264953526406522969734439541891339315927964944325630013913140003088141977984066160488261616911237556918671031004081) (12319190388332017747633487879399310943391918627562846111144742298030442055335597361248054807919359128657235704491845813808196157279710693426998143921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1092696821363 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1092696821362 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G037082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2192208449139 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2192208449138 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-6814806413 : Int) * 1 < (0 : Int) * 2192208449139 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6814806412 rfl
  have hBridge16 : q11EdgeS003G037082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G037082F00LogY) = N3.frac (6814806413) (2192208449139) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-6814806413) (2192208449139))
  have hInt18 : (2192208449139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (986913755383548189337594283121826711934303686513336890981814699452309260852192546787054108595185349482142102421032569909581385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2163520673123314588262839099111692219570203587465252696019079917338220277424992428499862584685929364950500455124028707296491005467553677515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-6814806413 : Int) * (986916934480830967324065915589657727639359319024160851992457560687151784894297241599838931853657370619368634359404557755073132 : Int) * (2163520673123314588262839099111692219570203587465252696019079917338220277424992428499862584685929364950500455124028707296491005467553677515 : Int) = (-6725647854198267701689037850795116158791713238497164276101743612201138670402053369182792732563374226801591151443522327050701263237595516 : Int) * 2192208449139 * 986913755383548189337594283121826711934303686513336890981814699452309260852192546787054108595185349482142102421032569909581385 := rfl
  have hBridge22 : (q11EdgeS003G037082F00LogY * q11EdgeS003G037082F00LogH0) = N3.frac (-6725647854198267701689037850795116158791713238497164276101743612201138670402053369182792732563374226801591151443522327050701263237595516) (2163520673123314588262839099111692219570203587465252696019079917338220277424992428499862584685929364950500455124028707296491005467553677515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2163520673123314588262839099111692219570203587465252696019079917338220277424992428499862584685929364950500455124028707296491005467553677515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2163520673123314588262839099111692219570203587465252696019079917338220277424992428499862584685929364950500455124028707296491005467553677515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6725647854198267701689037850795116158791713238497164276101743612201138670402053369182792732563374226801591151443522327050701263237595516 : Int) * (2163520673123314588262839099111692219570203587465252696019079917338220277424992428499862584685929364950500455124028707296491005467553677515 : Int) = (-13451295708396535403378075701590232317583426476994328552203487224402277340804106738365585465126748453603182302887044654101402526475191032 : Int) * 1 * 2163520673123314588262839099111692219570203587465252696019079917338220277424992428499862584685929364950500455124028707296491005467553677515 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G037082F00LogY * q11EdgeS003G037082F00LogH0)) = N3.frac (-13451295708396535403378075701590232317583426476994328552203487224402277340804106738365585465126748453603182302887044654101402526475191032) (2163520673123314588262839099111692219570203587465252696019079917338220277424992428499862584685929364950500455124028707296491005467553677515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2192208449139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (12319190388332017747633487879399310943391918627562846111144742298030442055335597361248054807919359128657235704491845813808196157279710693426998143921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27006233255853407787558232351479317310118428954795232212569532737119130312337853511481738967949370810808461055254847407559975049557253904268193882197286930534019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6814806413 : Int) * (10033264953526406522969734439541891339315927964944325630013913140003088141977984066160488261616911237556918671031004081 : Int) * (27006233255853407787558232351479317310118428954795232212569532737119130312337853511481738967949370810808461055254847407559975049557253904268193882197286930534019 : Int) = (68374758348619902137579178063497041881319344928548629491379080545718011909755820318882311692478148450954655811861523933027971453 : Int) * 2192208449139 * 12319190388332017747633487879399310943391918627562846111144742298030442055335597361248054807919359128657235704491845813808196157279710693426998143921 := rfl
  have hBridge32 : ((-q11EdgeS003G037082F00LogY) * q11EdgeS003G037082F00LogP6) = N3.frac (68374758348619902137579178063497041881319344928548629491379080545718011909755820318882311692478148450954655811861523933027971453) (27006233255853407787558232351479317310118428954795232212569532737119130312337853511481738967949370810808461055254847407559975049557253904268193882197286930534019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2192208449139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2192208449139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4805777884476419549841321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-6814806413 : Int) * (-6814806413 : Int) * (4805777884476419549841321 : Int) = (46441586446665926569 : Int) * 2192208449139 * 2192208449139 := rfl
  have hBridge37 : (q11EdgeS003G037082F00LogY * q11EdgeS003G037082F00LogY) = N3.frac (46441586446665926569) (4805777884476419549841321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G037082F00LogY ^ 2) = (q11EdgeS003G037082F00LogY * q11EdgeS003G037082F00LogY) := pow_two q11EdgeS003G037082F00LogY
  have hBridge39 : (q11EdgeS003G037082F00LogY ^ 2) = N3.frac (46441586446665926569) (4805777884476419549841321) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4805777884476419549841321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4805777884476419549841321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4805777884476419549841321 - (46441586446665926569 : Int) * 1) * (4805777884476419549841321 : Int) = (4805731442889972883914752 : Int) * 1 * 4805777884476419549841321 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G037082F00LogY ^ 2)) = N3.frac (4805731442889972883914752) (4805777884476419549841321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (27006233255853407787558232351479317310118428954795232212569532737119130312337853511481738967949370810808461055254847407559975049557253904268193882197286930534019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4805777884476419549841321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (27005972275769329851794160468054931715479114706164009747022953420529049731877901010877087062246283604378148873638530049745729311113385358007717340775928538595328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4805731442889972883914752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68374758348619902137579178063497041881319344928548629491379080545718011909755820318882311692478148450954655811861523933027971453 : Int) * 4805777884476419549841321 * (27005972275769329851794160468054931715479114706164009747022953420529049731877901010877087062246283604378148873638530049745729311113385358007717340775928538595328 : Int) = (68374758348619902137579178063497041881319344928548629491379080545718011909755820318882311692478148450954655811861523933027971453 : Int) * 27006233255853407787558232351479317310118428954795232212569532737119130312337853511481738967949370810808461055254847407559975049557253904268193882197286930534019 * (4805731442889972883914752 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G037082F00LogY) * q11EdgeS003G037082F00LogP6) / ((1 : Rat) - (q11EdgeS003G037082F00LogY ^ 2))) = N3.frac (68374758348619902137579178063497041881319344928548629491379080545718011909755820318882311692478148450954655811861523933027971453) (27005972275769329851794160468054931715479114706164009747022953420529049731877901010877087062246283604378148873638530049745729311113385358007717340775928538595328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (27005972275769329851794160468054931715479114706164009747022953420529049731877901010877087062246283604378148873638530049745729311113385358007717340775928538595328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (13502986137884664925897080234027465857739557353082004873511476710264524865938950505438543531123141802189074436819265024872864655556692679003858670387964269297664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (68374758348619902137579178063497041881319344928548629491379080545718011909755820318882311692478148450954655811861523933027971453 : Int) * (13502986137884664925897080234027465857739557353082004873511476710264524865938950505438543531123141802189074436819265024872864655556692679003858670387964269297664 : Int) = (68374758348619902137579178063497041881319344928548629491379080545718011909755820318882311692478148450954655811861523933027971453 : Int) * 1 * 27005972275769329851794160468054931715479114706164009747022953420529049731877901010877087062246283604378148873638530049745729311113385358007717340775928538595328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G037082F00LogY) * q11EdgeS003G037082F00LogP6) / ((1 : Rat) - (q11EdgeS003G037082F00LogY ^ 2)))) = N3.frac (68374758348619902137579178063497041881319344928548629491379080545718011909755820318882311692478148450954655811861523933027971453) (13502986137884664925897080234027465857739557353082004873511476710264524865938950505438543531123141802189074436819265024872864655556692679003858670387964269297664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G037082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G037082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G037082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G037082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((273174205341 : Int) * 1099511627776 - (1092696821363 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G037082F00LogUp - q11EdgeS003G037082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1092696821363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1092696821363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1092696821363 : Int) = (1 : Int) * 1099511627776 * (1092696821363 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G037082F00LogUp - q11EdgeS003G037082F00LogDown) / q11EdgeS003G037082F00LogDown) = N3.frac (1) (1092696821363) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2163520673123314588262839099111692219570203587465252696019079917338220277424992428499862584685929364950500455124028707296491005467553677515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13502986137884664925897080234027465857739557353082004873511476710264524865938950505438543531123141802189074436819265024872864655556692679003858670387964269297664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (742664237583656570924339412871510622175675654419510268043131219064548867626642277799119894211772799120399094025059576368007556055618097345212226871338034811371520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-13451295708396535403378075701590232317583426476994328552203487224402277340804106738365585465126748453603182302887044654101402526475191032 : Int) * 13502986137884664925897080234027465857739557353082004873511476710264524865938950505438543531123141802189074436819265024872864655556692679003858670387964269297664 - (68374758348619902137579178063497041881319344928548629491379080545718011909755820318882311692478148450954655811861523933027971453 : Int) * 2163520673123314588262839099111692219570203587465252696019079917338220277424992428499862584685929364950500455124028707296491005467553677515) * (742664237583656570924339412871510622175675654419510268043131219064548867626642277799119894211772799120399094025059576368007556055618097345212226871338034811371520 : Int) = (-4617379623818013001847997356046009924076503403409530870988198567967229952017259630160954290482585534242239120210886895870122366012727922333795519432246481494491 : Int) * 2163520673123314588262839099111692219570203587465252696019079917338220277424992428499862584685929364950500455124028707296491005467553677515 * 13502986137884664925897080234027465857739557353082004873511476710264524865938950505438543531123141802189074436819265024872864655556692679003858670387964269297664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G037082F00LogY * q11EdgeS003G037082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082F00LogY) * q11EdgeS003G037082F00LogP6) / ((1 : Rat) - (q11EdgeS003G037082F00LogY ^ 2))))) = N3.frac (-4617379623818013001847997356046009924076503403409530870988198567967229952017259630160954290482585534242239120210886895870122366012727922333795519432246481494491) (742664237583656570924339412871510622175675654419510268043131219064548867626642277799119894211772799120399094025059576368007556055618097345212226871338034811371520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G037082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (742664237583656570924339412871510622175675654419510268043131219064548867626642277799119894211772799120399094025059576368007556055618097345212226871338034811371520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (70825980909696251957353535926009237496917310182524706653893587023215185892738559513008107587029724037208470728403051029968982320367631659051153838285258752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4617379623818013001847997356046009924076503403409530870988198567967229952017259630160954290482585534242239120210886895870122366012727922333795519432246481494491 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 742664237583656570924339412871510622175675654419510268043131219064548867626642277799119894211772799120399094025059576368007556055618097345212226871338034811371520) * (70825980909696251957353535926009237496917310182524706653893587023215185892738559513008107587029724037208470728403051029968982320367631659051153838285258752000000000000000000000 : Int) = (146838139298212123355135203544012753971983624778584229000981644793391683524387128685159710235489741020475900684031673965428590588917435663140809239404807892250675708265612505877 : Int) * 742664237583656570924339412871510622175675654419510268043131219064548867626642277799119894211772799120399094025059576368007556055618097345212226871338034811371520 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G037082F00LogY * q11EdgeS003G037082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082F00LogY) * q11EdgeS003G037082F00LogP6) / ((1 : Rat) - (q11EdgeS003G037082F00LogY ^ 2))))) + ((q11EdgeS003G037082F00LogK : Rat) * L2.lo)) = N3.frac (146838139298212123355135203544012753971983624778584229000981644793391683524387128685159710235489741020475900684031673965428590588917435663140809239404807892250675708265612505877) (70825980909696251957353535926009237496917310182524706653893587023215185892738559513008107587029724037208470728403051029968982320367631659051153838285258752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2163520673123314588262839099111692219570203587465252696019079917338220277424992428499862584685929364950500455124028707296491005467553677515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13502986137884664925897080234027465857739557353082004873511476710264524865938950505438543531123141802189074436819265024872864655556692679003858670387964269297664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (247554745861218856974779804290503540725225218139836756014377073021516289208880759266373298070590933040133031341686525456002518685206032448404075623779344937123840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-13451295708396535403378075701590232317583426476994328552203487224402277340804106738365585465126748453603182302887044654101402526475191032 : Int) * 13502986137884664925897080234027465857739557353082004873511476710264524865938950505438543531123141802189074436819265024872864655556692679003858670387964269297664 + (68374758348619902137579178063497041881319344928548629491379080545718011909755820318882311692478148450954655811861523933027971453 : Int) * 2163520673123314588262839099111692219570203587465252696019079917338220277424992428499862584685929364950500455124028707296491005467553677515) * (247554745861218856974779804290503540725225218139836756014377073021516289208880759266373298070590933040133031341686525456002518685206032448404075623779344937123840 : Int) = (-1539126541272671000615999118679496233552718404724799053800404631120094941358373093638967530540852184310721993325269947194649923227707636731496917266537801544887 : Int) * 2163520673123314588262839099111692219570203587465252696019079917338220277424992428499862584685929364950500455124028707296491005467553677515 * 13502986137884664925897080234027465857739557353082004873511476710264524865938950505438543531123141802189074436819265024872864655556692679003858670387964269297664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G037082F00LogY * q11EdgeS003G037082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082F00LogY) * q11EdgeS003G037082F00LogP6) / ((1 : Rat) - (q11EdgeS003G037082F00LogY ^ 2))))) = N3.frac (-1539126541272671000615999118679496233552718404724799053800404631120094941358373093638967530540852184310721993325269947194649923227707636731496917266537801544887) (247554745861218856974779804290503540725225218139836756014377073021516289208880759266373298070590933040133031341686525456002518685206032448404075623779344937123840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (247554745861218856974779804290503540725225218139836756014377073021516289208880759266373298070590933040133031341686525456002518685206032448404075623779344937123840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1092696821363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (247554745861218856974779804290503540725225218139836756014377073021516289208880759266373298070590933040133031341686525456002518685206032448404075623779344937123840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1539126541272671000615999118679496233552718404724799053800404631120094941358373093638967530540852184310721993325269947194649923227707636731496917266537801544887 : Int) * 1092696821363 + (1 : Int) * 247554745861218856974779804290503540725225218139836756014377073021516289208880759266373298070590933040133031341686525456002518685206032448404075623779344937123840) * (247554745861218856974779804290503540725225218139836756014377073021516289208880759266373298070590933040133031341686525456002518685206032448404075623779344937123840 : Int) = (-1539126541046117082803347419925458000981720870632080106223106080487798648494908512460833841892817974379260579441452545568054719043848791619632835369664218625207 : Int) * 247554745861218856974779804290503540725225218139836756014377073021516289208880759266373298070590933040133031341686525456002518685206032448404075623779344937123840 * 1092696821363 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G037082F00LogY * q11EdgeS003G037082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082F00LogY) * q11EdgeS003G037082F00LogP6) / ((1 : Rat) - (q11EdgeS003G037082F00LogY ^ 2))))) + ((q11EdgeS003G037082F00LogUp - q11EdgeS003G037082F00LogDown) / q11EdgeS003G037082F00LogDown)) = N3.frac (-1539126541046117082803347419925458000981720870632080106223106080487798648494908512460833841892817974379260579441452545568054719043848791619632835369664218625207) (247554745861218856974779804290503540725225218139836756014377073021516289208880759266373298070590933040133031341686525456002518685206032448404075623779344937123840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G037082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (247554745861218856974779804290503540725225218139836756014377073021516289208880759266373298070590933040133031341686525456002518685206032448404075623779344937123840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (23608660303232083985784511975336412498972436727508235551297862341071728630912853171002702529009908012402823576134350343322994106789210553017051279428419584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1539126541046117082803347419925458000981720870632080106223106080487798648494908512460833841892817974379260579441452545568054719043848791619632835369664218625207 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 247554745861218856974779804290503540725225218139836756014377073021516289208880759266373298070590933040133031341686525456002518685206032448404075623779344937123840) * (23608660303232083985784511975336412498972436727508235551297862341071728630912853171002702529009908012402823576134350343322994106789210553017051279428419584000000000000000000000 : Int) = (48946046432758980317052474330987541857502345161069717010122273731184550738122924367004152379562790083801498331105353458921421481596732154074169526789076058766077422946842291961 : Int) * 247554745861218856974779804290503540725225218139836756014377073021516289208880759266373298070590933040133031341686525456002518685206032448404075623779344937123840 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G037082F00LogY * q11EdgeS003G037082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082F00LogY) * q11EdgeS003G037082F00LogP6) / ((1 : Rat) - (q11EdgeS003G037082F00LogY ^ 2))))) + ((q11EdgeS003G037082F00LogUp - q11EdgeS003G037082F00LogDown) / q11EdgeS003G037082F00LogDown)) + ((q11EdgeS003G037082F00LogK : Rat) * L2.hi)) = N3.frac (48946046432758980317052474330987541857502345161069717010122273731184550738122924367004152379562790083801498331105353458921421481596732154074169526789076058766077422946842291961) (23608660303232083985784511975336412498972436727508235551297862341071728630912853171002702529009908012402823576134350343322994106789210553017051279428419584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (70825980909696251957353535926009237496917310182524706653893587023215185892738559513008107587029724037208470728403051029968982320367631659051153838285258752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2279534141083 : Int) * 70825980909696251957353535926009237496917310182524706653893587023215185892738559513008107587029724037208470728403051029968982320367631659051153838285258752000000000000000000000 ≤ (146838139298212123355135203544012753971983624778584229000981644793391683524387128685159710235489741020475900684031673965428590588917435663140809239404807892250675708265612505877 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30845344711764114370096941181167252721806074881421716033181604753961627243120321540755779623606452397181390233547782119242580937614903996194816228383555815025304102482636439552 rfl
  have hInt115 : (146838139298212123355135203544012753971983624778584229000981644793391683524387128685159710235489741020475900684031673965428590588917435663140809239404807892250675708265612505877 : Int) * 1099511627776 < ((2279534141083 : Int)+1) * 70825980909696251957353535926009237496917310182524706653893587023215185892738559513008107587029724037208470728403051029968982320367631659051153838285258752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39980636197932137587256594744841984775111235301102990620711982269253558649618237972252327963423271640027080494855268910726401382752727662856337609901702936974695897517363560447 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G037082F00LogY * q11EdgeS003G037082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082F00LogY) * q11EdgeS003G037082F00LogP6) / ((1 : Rat) - (q11EdgeS003G037082F00LogY ^ 2))))) + ((q11EdgeS003G037082F00LogK : Rat) * L2.lo))) = N3.frac (2279534141083) 1099511627776 := root129_rdn_cert (2279534141083 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (23608660303232083985784511975336412498972436727508235551297862341071728630912853171002702529009908012402823576134350343322994106789210553017051279428419584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2279534141085 : Int)-1) * 23608660303232083985784511975336412498972436727508235551297862341071728630912853171002702529009908012402823576134350343322994106789210553017051279428419584000000000000000000000 < (48946046432758980317052474330987541857502345161069717010122273731184550738122924367004152379562790083801498331105353458921421481596732154074169526789076058766077422946842291961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10429021437661850463967487524282577554139972255091205868758054033736865528618722894871866262256820461593004111402196899259747318216333576986941115955832258725783153197749108735 rfl
  have hInt119 : (48946046432758980317052474330987541857502345161069717010122273731184550738122924367004152379562790083801498331105353458921421481596732154074169526789076058766077422946842291961 : Int) * 1099511627776 ≤ (2279534141085 : Int) * 23608660303232083985784511975336412498972436727508235551297862341071728630912853171002702529009908012402823576134350343322994106789210553017051279428419584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13179638865570233521817024451053834944832464472417029682539808307334863102294130276130836266753087550809819464732153444063246788572876976030110163472587325274216846802250891264 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G037082F00LogY * q11EdgeS003G037082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082F00LogY) * q11EdgeS003G037082F00LogP6) / ((1 : Rat) - (q11EdgeS003G037082F00LogY ^ 2))))) + ((q11EdgeS003G037082F00LogUp - q11EdgeS003G037082F00LogDown) / q11EdgeS003G037082F00LogDown)) + ((q11EdgeS003G037082F00LogK : Rat) * L2.hi))) = N3.frac (2279534141085) 1099511627776 := root129_rup_cert (2279534141085 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G037082F00LogPositive.lo = N3.frac (2279534141083) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G037082F00LogPositive.hi = N3.frac (2279534141085) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2279534141083 : Int) * 1099511627776 = (2279534141083 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G037082F00LogY * q11EdgeS003G037082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082F00LogY) * q11EdgeS003G037082F00LogP6) / ((1 : Rat) - (q11EdgeS003G037082F00LogY ^ 2))))) + ((q11EdgeS003G037082F00LogK : Rat) * L2.lo))) = q11EdgeS003G037082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2279534141085 : Int) * 1099511627776 = (2279534141085 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G037082F00LogY * q11EdgeS003G037082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082F00LogY) * q11EdgeS003G037082F00LogP6) / ((1 : Rat) - (q11EdgeS003G037082F00LogY ^ 2))))) + ((q11EdgeS003G037082F00LogUp - q11EdgeS003G037082F00LogDown) / q11EdgeS003G037082F00LogDown)) + ((q11EdgeS003G037082F00LogK : Rat) * L2.hi))) = q11EdgeS003G037082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G037082F00LogValue : QI := ⟨((2279534141083 : Rat) / 1099511627776), ((2279534141085 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G037082F00LogValue_exact : logI q11EdgeS003G037082F00LogArgument = q11EdgeS003G037082F00LogValue := by
  refine q11LogI082_exact q11EdgeS003G037082F00LogArgument q11EdgeS003G037082F00LogK q11EdgeS003G037082F00LogPositive q11EdgeS003G037082F00LogValue q11EdgeS003G037082F00LogK_exact q11EdgeS003G037082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082F00LogArgument = N3.frac (221171231310728199702308841530631309510459001) (27818825840013550286627689322685000025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27818825840013550286627689322685000025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27818825840013550286627689322685000024999999 rfl
  have hInt7 : (0 : Int) * 27818825840013550286627689322685000025000000 < (221171231310728199702308841530631309510459001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221171231310728199702308841530631309510459000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G037082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G037082F00LogPositive.lo = N3.frac (2279534141083) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G037082F00LogPositive.hi = N3.frac (2279534141085) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G037082F00LogValue.lo = N3.frac (2279534141083) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G037082F00LogValue.hi = N3.frac (2279534141085) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2279534141083 : Int) * 1099511627776 = (2279534141083 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G037082F00LogPositive.lo = q11EdgeS003G037082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2279534141085 : Int) * 1099511627776 = (2279534141085 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G037082F00LogPositive.hi = q11EdgeS003G037082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G037082F00AtanMagnitude : Rat := ((14627969550571795104501 : Rat) / 2682114490150000000000)
def q11EdgeS003G037082F00AtanReduced : Rat := ((2682114490150000000000 : Rat) / 14627969550571795104501)
def q11EdgeS003G037082F00AtanRatio : Rat := ((-3899511589971795104501 : Rat) / 61193992692437180418004)
def q11EdgeS003G037082F00AtanDown : Rat := ((-17516255057 : Rat) / 274877906944)
def q11EdgeS003G037082F00AtanUp : Rat := ((-70065020227 : Rat) / 1099511627776)
def q11EdgeS003G037082F00AtanIndex : Nat := 1
theorem q11EdgeS003G037082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G037082F00AtanArgument = q11EdgeS003G037082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G037082F00AtanArgument = N3.frac (14627969550571795104501) (2682114490150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt5 : (0 : Int) * 2682114490150000000000 ≤ (14627969550571795104501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14627969550571795104501 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G037082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G037082F00AtanMagnitude = N3.frac (14627969550571795104501) (2682114490150000000000) := rfl
  have hInt8 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14627969550571795104501 : Int) * 2682114490150000000000 = (14627969550571795104501 : Int) * 2682114490150000000000 := rfl
  have hBridge11 : q11EdgeS003G037082F00AtanArgument = q11EdgeS003G037082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G037082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G037082F00AtanMagnitude = q11EdgeS003G037082F00AtanReduced := by
  have hBridge1 : q11EdgeS003G037082F00AtanMagnitude = N3.frac (14627969550571795104501) (2682114490150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt5 : (1 : Int) * 2682114490150000000000 < (14627969550571795104501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11945855060421795104500 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G037082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14627969550571795104501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14627969550571795104501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2682114490150000000000 * (14627969550571795104501 : Int) = (2682114490150000000000 : Int) * 1 * (14627969550571795104501 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G037082F00AtanMagnitude) = N3.frac (2682114490150000000000) (14627969550571795104501) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G037082F00AtanReduced = N3.frac (2682114490150000000000) (14627969550571795104501) := rfl
  have hInt14 : (14627969550571795104501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14627969550571795104501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2682114490150000000000 : Int) * 14627969550571795104501 = (2682114490150000000000 : Int) * 14627969550571795104501 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G037082F00AtanMagnitude) = q11EdgeS003G037082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G037082F00AtanIndex_exact : atIdx q11EdgeS003G037082F00AtanReduced = q11EdgeS003G037082F00AtanIndex := by
  have hBridge1 : q11EdgeS003G037082F00AtanReduced = N3.frac (2682114490150000000000) (14627969550571795104501) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (14627969550571795104501 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14627969550571795104500 rfl
  have hInt12 : (1 : Int) * 14627969550571795104501 ≤ (2682114490150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6828946370628204895499 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G037082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (14627969550571795104501 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14627969550571795104500 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2682114490150000000000 : Int) * 8 < (3 : Int) * 14627969550571795104501 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22426992730515385313502 rfl
  have hBridge25 : q11EdgeS003G037082F00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G037082F00AtanIndex]
theorem q11EdgeS003G037082F00AtanRatio_exact : (q11EdgeS003G037082F00AtanReduced - (q11EdgeS003G037082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G037082F00AtanReduced * ((q11EdgeS003G037082F00AtanIndex : Rat) / 4)) = q11EdgeS003G037082F00AtanRatio := by
  have hBridge1 : q11EdgeS003G037082F00AtanReduced = N3.frac (2682114490150000000000) (14627969550571795104501) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G037082F00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G037082F00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G037082F00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G037082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14627969550571795104501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58511878202287180418004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2682114490150000000000 : Int) * 4 - (1 : Int) * 14627969550571795104501) * (58511878202287180418004 : Int) = (-3899511589971795104501 : Int) * 14627969550571795104501 * 4 := rfl
  have hBridge16 : (q11EdgeS003G037082F00AtanReduced - ((q11EdgeS003G037082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3899511589971795104501) (58511878202287180418004) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14627969550571795104501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14627969550571795104501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2682114490150000000000 : Int) * (1 : Int) * (14627969550571795104501 : Int) = (670528622537500000000 : Int) * 14627969550571795104501 * 4 := rfl
  have hBridge22 : (q11EdgeS003G037082F00AtanReduced * ((q11EdgeS003G037082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (670528622537500000000) (14627969550571795104501) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14627969550571795104501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14627969550571795104501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 14627969550571795104501 + (670528622537500000000 : Int) * 1) * (14627969550571795104501 : Int) = (15298498173109295104501 : Int) * 1 * 14627969550571795104501 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G037082F00AtanReduced * ((q11EdgeS003G037082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (15298498173109295104501) (14627969550571795104501) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (58511878202287180418004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (14627969550571795104501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61193992692437180418004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15298498173109295104501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-3899511589971795104501 : Int) * 14627969550571795104501 * (61193992692437180418004 : Int) = (-3899511589971795104501 : Int) * 58511878202287180418004 * (15298498173109295104501 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G037082F00AtanReduced - ((q11EdgeS003G037082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G037082F00AtanReduced * ((q11EdgeS003G037082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3899511589971795104501) (61193992692437180418004) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G037082F00AtanRatio = N3.frac (-3899511589971795104501) (61193992692437180418004) := rfl
  have hInt35 : (61193992692437180418004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (61193992692437180418004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-3899511589971795104501 : Int) * 61193992692437180418004 = (-3899511589971795104501 : Int) * 61193992692437180418004 := rfl
  have hBridge38 : ((q11EdgeS003G037082F00AtanReduced - ((q11EdgeS003G037082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G037082F00AtanReduced * ((q11EdgeS003G037082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G037082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G037082F00AtanDown_exact : rdn q11EdgeS003G037082F00AtanRatio = q11EdgeS003G037082F00AtanDown := by
  have hBridge1 : q11EdgeS003G037082F00AtanRatio = N3.frac (-3899511589971795104501) (61193992692437180418004) := rfl
  have hInt2 : 0 < (61193992692437180418004 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-70065020228 : Int) * 61193992692437180418004 ≤ (-3899511589971795104501 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6428915328093221165136 rfl
  have hInt4 : (-3899511589971795104501 : Int) * 1099511627776 < ((-70065020228 : Int)+1) * 61193992692437180418004 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54765077364343959252867 rfl
  have hBridge5 : (rdn q11EdgeS003G037082F00AtanRatio) = N3.frac (-70065020228) 1099511627776 := root129_rdn_cert (-70065020228 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G037082F00AtanDown = N3.frac (-17516255057) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-70065020228 : Int) * 274877906944 = (-17516255057 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G037082F00AtanRatio) = q11EdgeS003G037082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G037082F00AtanUp_exact : rup q11EdgeS003G037082F00AtanRatio = q11EdgeS003G037082F00AtanUp := by
  have hBridge1 : q11EdgeS003G037082F00AtanRatio = N3.frac (-3899511589971795104501) (61193992692437180418004) := rfl
  have hInt2 : 0 < (61193992692437180418004 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-70065020227 : Int)-1) * 61193992692437180418004 < (-3899511589971795104501 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6428915328093221165135 rfl
  have hInt4 : (-3899511589971795104501 : Int) * 1099511627776 ≤ (-70065020227 : Int) * 61193992692437180418004 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54765077364343959252868 rfl
  have hBridge5 : (rup q11EdgeS003G037082F00AtanRatio) = N3.frac (-70065020227) 1099511627776 := root129_rup_cert (-70065020227 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G037082F00AtanUp = N3.frac (-70065020227) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-70065020227 : Int) * 1099511627776 = (-70065020227 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G037082F00AtanRatio) = q11EdgeS003G037082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G037082F00AtanH0 : Rat := ((1217353570630201262423222786635671696014973721037645762170433332747461737703828333339997196003066395690639167572927539 : Rat) / (495 * 2 ^ 380))
def q11EdgeS003G037082F00AtanH1 : Rat := ((5364710284900746723848655615001824621671604158890733203280310161972673139174687822971054314669 : Rat) / (495 * 2 ^ 304))
def q11EdgeS003G037082F00AtanH2 : Rat := ((42581080310744759912465921590063415966363131532403471400916982661553779 : Rat) / (495 * 2 ^ 228))
def q11EdgeS003G037082F00AtanH3 : Rat := ((563410956603384022685685363335762964707666320639 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G037082F00AtanH4 : Rat := ((828375128264060654951255 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G037082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G037082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G037082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G037082F00AtanP1 : Rat := ((306819191221878073249 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G037082F00AtanP2 : Rat := ((94138016102047382919023722506688609416001 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G037082F00AtanP3 : Rat := ((28883349963662313103087687735486588167840114447628420990657249 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G037082F00AtanP4 : Rat := ((8861966075629332342392032148050279440451208278329889616492317663364817238274832001 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G037082F00AtanP5 : Rat := ((2719021263960312523221496383749003022062235113153031487241307590902770539868173633211172252111047241249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G037082F00AtanP6 : Rat := ((834247905123391743652563020127565842370540034829253545585732940495477271293850928671292506747838492761851244234944996248001 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G037082F00AtanH6_exact : hsum (-q11EdgeS003G037082F00AtanDown ^ 2) 6 0 = q11EdgeS003G037082F00AtanH6 := by
  have hBridge1 : q11EdgeS003G037082F00AtanDown = N3.frac (-17516255057) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17516255057 : Int) * (-17516255057 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (306819191221878073249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G037082F00AtanDown * q11EdgeS003G037082F00AtanDown) = N3.frac (306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F00AtanDown ^ 2) = (q11EdgeS003G037082F00AtanDown * q11EdgeS003G037082F00AtanDown) := pow_two q11EdgeS003G037082F00AtanDown
  have hBridge8 : (q11EdgeS003G037082F00AtanDown ^ 2) = N3.frac (306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082F00AtanDown ^ 2)) = N3.frac (-306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G037082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G037082F00AtanH5_exact : hsum (-q11EdgeS003G037082F00AtanDown ^ 2) 5 1 = q11EdgeS003G037082F00AtanH5 := by
  have hBridge1 : q11EdgeS003G037082F00AtanDown = N3.frac (-17516255057) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17516255057 : Int) * (-17516255057 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (306819191221878073249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G037082F00AtanDown * q11EdgeS003G037082F00AtanDown) = N3.frac (306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F00AtanDown ^ 2) = (q11EdgeS003G037082F00AtanDown * q11EdgeS003G037082F00AtanDown) := pow_two q11EdgeS003G037082F00AtanDown
  have hBridge8 : (q11EdgeS003G037082F00AtanDown ^ 2) = N3.frac (306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082F00AtanDown ^ 2)) = N3.frac (-306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-306819191221878073249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G037082F00AtanDown ^ 2)) * q11EdgeS003G037082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G037082F00AtanDown ^ 2)) * q11EdgeS003G037082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G037082F00AtanDown ^ 2)) * q11EdgeS003G037082F00AtanH6)) = q11EdgeS003G037082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082F00AtanDown ^ 2) 5 0 q11EdgeS003G037082F00AtanH6 q11EdgeS003G037082F00AtanH5 q11EdgeS003G037082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c329776638c66a15 : q11EdgeS003G037082F00AtanH4 = N3.frac (828375128264060654951255) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G037082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F00AtanH4_exact : hsum (-q11EdgeS003G037082F00AtanDown ^ 2) 4 2 = q11EdgeS003G037082F00AtanH4 := by
  have hBridge1 : q11EdgeS003G037082F00AtanDown = N3.frac (-17516255057) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17516255057 : Int) * (-17516255057 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (306819191221878073249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G037082F00AtanDown * q11EdgeS003G037082F00AtanDown) = N3.frac (306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F00AtanDown ^ 2) = (q11EdgeS003G037082F00AtanDown * q11EdgeS003G037082F00AtanDown) := pow_two q11EdgeS003G037082F00AtanDown
  have hBridge8 : (q11EdgeS003G037082F00AtanDown ^ 2) = N3.frac (306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082F00AtanDown ^ 2)) = N3.frac (-306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082F00AtanH4 = N3.frac (828375128264060654951255) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c329776638c66a15
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-306819191221878073249 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-306819191221878073249 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G037082F00AtanDown ^ 2)) * q11EdgeS003G037082F00AtanH5) = N3.frac (-306819191221878073249) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-306819191221878073249 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828375128264060654951255 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G037082F00AtanDown ^ 2)) * q11EdgeS003G037082F00AtanH5)) = N3.frac (828375128264060654951255) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828375128264060654951255 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828375128264060654951255 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G037082F00AtanDown ^ 2)) * q11EdgeS003G037082F00AtanH5)) = q11EdgeS003G037082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082F00AtanDown ^ 2) 4 1 q11EdgeS003G037082F00AtanH5 q11EdgeS003G037082F00AtanH4 q11EdgeS003G037082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d37c59d10b96cb72 : q11EdgeS003G037082F00AtanH3 = N3.frac (563410956603384022685685363335762964707666320639) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G037082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F00AtanH3_exact : hsum (-q11EdgeS003G037082F00AtanDown ^ 2) 3 3 = q11EdgeS003G037082F00AtanH3 := by
  have hBridge1 : q11EdgeS003G037082F00AtanDown = N3.frac (-17516255057) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17516255057 : Int) * (-17516255057 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (306819191221878073249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G037082F00AtanDown * q11EdgeS003G037082F00AtanDown) = N3.frac (306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F00AtanDown ^ 2) = (q11EdgeS003G037082F00AtanDown * q11EdgeS003G037082F00AtanDown) := pow_two q11EdgeS003G037082F00AtanDown
  have hBridge8 : (q11EdgeS003G037082F00AtanDown ^ 2) = N3.frac (306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082F00AtanDown ^ 2)) = N3.frac (-306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082F00AtanH3 = N3.frac (563410956603384022685685363335762964707666320639) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d37c59d10b96cb72
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082F00AtanH4 = N3.frac (828375128264060654951255) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c329776638c66a15
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-306819191221878073249 : Int) * (828375128264060654951255 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-254161386882298601913697223748158471414477495 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082F00AtanDown ^ 2)) * q11EdgeS003G037082F00AtanH4) = N3.frac (-254161386882298601913697223748158471414477495) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-254161386882298601913697223748158471414477495 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563410956603384022685685363335762964707666320639 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G037082F00AtanDown ^ 2)) * q11EdgeS003G037082F00AtanH4)) = N3.frac (563410956603384022685685363335762964707666320639) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563410956603384022685685363335762964707666320639 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563410956603384022685685363335762964707666320639 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G037082F00AtanDown ^ 2)) * q11EdgeS003G037082F00AtanH4)) = q11EdgeS003G037082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082F00AtanDown ^ 2) 3 2 q11EdgeS003G037082F00AtanH4 q11EdgeS003G037082F00AtanH3 q11EdgeS003G037082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3eb41dde36250ff8 : q11EdgeS003G037082F00AtanH2 = N3.frac (42581080310744759912465921590063415966363131532403471400916982661553779) (((495 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G037082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F00AtanH2_exact : hsum (-q11EdgeS003G037082F00AtanDown ^ 2) 2 4 = q11EdgeS003G037082F00AtanH2 := by
  have hBridge1 : q11EdgeS003G037082F00AtanDown = N3.frac (-17516255057) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17516255057 : Int) * (-17516255057 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (306819191221878073249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G037082F00AtanDown * q11EdgeS003G037082F00AtanDown) = N3.frac (306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F00AtanDown ^ 2) = (q11EdgeS003G037082F00AtanDown * q11EdgeS003G037082F00AtanDown) := pow_two q11EdgeS003G037082F00AtanDown
  have hBridge8 : (q11EdgeS003G037082F00AtanDown ^ 2) = N3.frac (306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082F00AtanDown ^ 2)) = N3.frac (-306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082F00AtanH2 = N3.frac (42581080310744759912465921590063415966363131532403471400916982661553779) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3eb41dde36250ff8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082F00AtanH3 = N3.frac (563410956603384022685685363335762964707666320639) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d37c59d10b96cb72
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-306819191221878073249 : Int) * (563410956603384022685685363335762964707666320639 : Int) * (((99 * 2 ^ 228 : Nat) : Int) : Int) = (-24695042004370704457326061555135804135621046580159081830227194640873 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082F00AtanDown ^ 2)) * q11EdgeS003G037082F00AtanH3) = N3.frac (-24695042004370704457326061555135804135621046580159081830227194640873) (((99 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 228 : Nat) : Int) + (-24695042004370704457326061555135804135621046580159081830227194640873 : Int) * 5) * (((495 * 2 ^ 228 : Nat) : Int) : Int) = (42581080310744759912465921590063415966363131532403471400916982661553779 : Int) * 5 * ((99 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G037082F00AtanDown ^ 2)) * q11EdgeS003G037082F00AtanH3)) = N3.frac (42581080310744759912465921590063415966363131532403471400916982661553779) (((495 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (42581080310744759912465921590063415966363131532403471400916982661553779 : Int) * ((495 * 2 ^ 228 : Nat) : Int) = (42581080310744759912465921590063415966363131532403471400916982661553779 : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G037082F00AtanDown ^ 2)) * q11EdgeS003G037082F00AtanH3)) = q11EdgeS003G037082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082F00AtanDown ^ 2) 2 3 q11EdgeS003G037082F00AtanH3 q11EdgeS003G037082F00AtanH2 q11EdgeS003G037082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e0046b5eebf8e1d2 : q11EdgeS003G037082F00AtanH1 = N3.frac (5364710284900746723848655615001824621671604158890733203280310161972673139174687822971054314669) (((495 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G037082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F00AtanH1_exact : hsum (-q11EdgeS003G037082F00AtanDown ^ 2) 1 5 = q11EdgeS003G037082F00AtanH1 := by
  have hBridge1 : q11EdgeS003G037082F00AtanDown = N3.frac (-17516255057) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17516255057 : Int) * (-17516255057 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (306819191221878073249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G037082F00AtanDown * q11EdgeS003G037082F00AtanDown) = N3.frac (306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F00AtanDown ^ 2) = (q11EdgeS003G037082F00AtanDown * q11EdgeS003G037082F00AtanDown) := pow_two q11EdgeS003G037082F00AtanDown
  have hBridge8 : (q11EdgeS003G037082F00AtanDown ^ 2) = N3.frac (306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082F00AtanDown ^ 2)) = N3.frac (-306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082F00AtanH1 = N3.frac (5364710284900746723848655615001824621671604158890733203280310161972673139174687822971054314669) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e0046b5eebf8e1d2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082F00AtanH2 = N3.frac (42581080310744759912465921590063415966363131532403471400916982661553779) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3eb41dde36250ff8
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-306819191221878073249 : Int) * (42581080310744759912465921590063415966363131532403471400916982661553779 : Int) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (-13064692622296543900041002398933723504272400387338498399100624322893492200521081353114757971 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082F00AtanDown ^ 2)) * q11EdgeS003G037082F00AtanH2) = N3.frac (-13064692622296543900041002398933723504272400387338498399100624322893492200521081353114757971) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 304 : Nat) : Int) + (-13064692622296543900041002398933723504272400387338498399100624322893492200521081353114757971 : Int) * 3) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (5364710284900746723848655615001824621671604158890733203280310161972673139174687822971054314669 : Int) * 3 * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G037082F00AtanDown ^ 2)) * q11EdgeS003G037082F00AtanH2)) = N3.frac (5364710284900746723848655615001824621671604158890733203280310161972673139174687822971054314669) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (5364710284900746723848655615001824621671604158890733203280310161972673139174687822971054314669 : Int) * ((495 * 2 ^ 304 : Nat) : Int) = (5364710284900746723848655615001824621671604158890733203280310161972673139174687822971054314669 : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G037082F00AtanDown ^ 2)) * q11EdgeS003G037082F00AtanH2)) = q11EdgeS003G037082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082F00AtanDown ^ 2) 1 4 q11EdgeS003G037082F00AtanH2 q11EdgeS003G037082F00AtanH1 q11EdgeS003G037082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_549fb8efd08be348 : q11EdgeS003G037082F00AtanH0 = N3.frac (1217353570630201262423222786635671696014973721037645762170433332747461737703828333339997196003066395690639167572927539) (((495 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G037082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F00AtanH0_exact : hsum (-q11EdgeS003G037082F00AtanDown ^ 2) 0 6 = q11EdgeS003G037082F00AtanH0 := by
  have hBridge1 : q11EdgeS003G037082F00AtanDown = N3.frac (-17516255057) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17516255057 : Int) * (-17516255057 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (306819191221878073249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G037082F00AtanDown * q11EdgeS003G037082F00AtanDown) = N3.frac (306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F00AtanDown ^ 2) = (q11EdgeS003G037082F00AtanDown * q11EdgeS003G037082F00AtanDown) := pow_two q11EdgeS003G037082F00AtanDown
  have hBridge8 : (q11EdgeS003G037082F00AtanDown ^ 2) = N3.frac (306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082F00AtanDown ^ 2)) = N3.frac (-306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082F00AtanH0 = N3.frac (1217353570630201262423222786635671696014973721037645762170433332747461737703828333339997196003066395690639167572927539) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_549fb8efd08be348
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082F00AtanH1 = N3.frac (5364710284900746723848655615001824621671604158890733203280310161972673139174687822971054314669) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e0046b5eebf8e1d2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-306819191221878073249 : Int) * (5364710284900746723848655615001824621671604158890733203280310161972673139174687822971054314669 : Int) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (-1645996070752938206660016462521356079680712642378994119216994446390279601866619950631666257435681946815885877189581 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082F00AtanDown ^ 2)) * q11EdgeS003G037082F00AtanH1) = N3.frac (-1645996070752938206660016462521356079680712642378994119216994446390279601866619950631666257435681946815885877189581) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 380 : Nat) : Int) + (-1645996070752938206660016462521356079680712642378994119216994446390279601866619950631666257435681946815885877189581 : Int) * 1) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (1217353570630201262423222786635671696014973721037645762170433332747461737703828333339997196003066395690639167572927539 : Int) * 1 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G037082F00AtanDown ^ 2)) * q11EdgeS003G037082F00AtanH1)) = N3.frac (1217353570630201262423222786635671696014973721037645762170433332747461737703828333339997196003066395690639167572927539) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1217353570630201262423222786635671696014973721037645762170433332747461737703828333339997196003066395690639167572927539 : Int) * ((495 * 2 ^ 380 : Nat) : Int) = (1217353570630201262423222786635671696014973721037645762170433332747461737703828333339997196003066395690639167572927539 : Int) * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G037082F00AtanDown ^ 2)) * q11EdgeS003G037082F00AtanH1)) = q11EdgeS003G037082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082F00AtanDown ^ 2) 0 5 q11EdgeS003G037082F00AtanH1 q11EdgeS003G037082F00AtanH0 q11EdgeS003G037082F00AtanH1_exact hBridge33
theorem q11EdgeS003G037082F00AtanP0_exact : (q11EdgeS003G037082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G037082F00AtanP0 := by
  have hBridge1 : q11EdgeS003G037082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G037082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9516e7c54ed97255 : q11EdgeS003G037082F00AtanP1 = N3.frac (306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G037082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F00AtanP1_exact : (q11EdgeS003G037082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G037082F00AtanP1 := by
  have hBridge1 : q11EdgeS003G037082F00AtanP1 = N3.frac (306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9516e7c54ed97255
  have hBridge2 : q11EdgeS003G037082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G037082F00AtanDown = N3.frac (-17516255057) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17516255057 : Int) * (-17516255057 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (306819191221878073249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G037082F00AtanDown * q11EdgeS003G037082F00AtanDown) = N3.frac (306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F00AtanDown ^ 2) = (q11EdgeS003G037082F00AtanDown * q11EdgeS003G037082F00AtanDown) := pow_two q11EdgeS003G037082F00AtanDown
  have hBridge10 : (q11EdgeS003G037082F00AtanDown ^ 2) = N3.frac (306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (306819191221878073249 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (306819191221878073249 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082F00AtanP0 * (q11EdgeS003G037082F00AtanDown ^ 2)) = N3.frac (306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (306819191221878073249 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (306819191221878073249 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082F00AtanP0 * (q11EdgeS003G037082F00AtanDown ^ 2)) = q11EdgeS003G037082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F00AtanDown ^ 2) 0 q11EdgeS003G037082F00AtanP0 q11EdgeS003G037082F00AtanP1 q11EdgeS003G037082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bdeeb0631fbfdfcc : q11EdgeS003G037082F00AtanP2 = N3.frac (94138016102047382919023722506688609416001) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G037082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F00AtanP2_exact : (q11EdgeS003G037082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G037082F00AtanP2 := by
  have hBridge1 : q11EdgeS003G037082F00AtanP2 = N3.frac (94138016102047382919023722506688609416001) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_bdeeb0631fbfdfcc
  have hBridge2 : q11EdgeS003G037082F00AtanP1 = N3.frac (306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9516e7c54ed97255
  have hBridge3 : q11EdgeS003G037082F00AtanDown = N3.frac (-17516255057) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17516255057 : Int) * (-17516255057 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (306819191221878073249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G037082F00AtanDown * q11EdgeS003G037082F00AtanDown) = N3.frac (306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F00AtanDown ^ 2) = (q11EdgeS003G037082F00AtanDown * q11EdgeS003G037082F00AtanDown) := pow_two q11EdgeS003G037082F00AtanDown
  have hBridge10 : (q11EdgeS003G037082F00AtanDown ^ 2) = N3.frac (306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (306819191221878073249 : Int) * (306819191221878073249 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (94138016102047382919023722506688609416001 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082F00AtanP1 * (q11EdgeS003G037082F00AtanDown ^ 2)) = N3.frac (94138016102047382919023722506688609416001) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94138016102047382919023722506688609416001 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (94138016102047382919023722506688609416001 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082F00AtanP1 * (q11EdgeS003G037082F00AtanDown ^ 2)) = q11EdgeS003G037082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F00AtanDown ^ 2) 1 q11EdgeS003G037082F00AtanP1 q11EdgeS003G037082F00AtanP2 q11EdgeS003G037082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7a0ab95b8f53be0b : q11EdgeS003G037082F00AtanP3 = N3.frac (28883349963662313103087687735486588167840114447628420990657249) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G037082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F00AtanP3_exact : (q11EdgeS003G037082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G037082F00AtanP3 := by
  have hBridge1 : q11EdgeS003G037082F00AtanP3 = N3.frac (28883349963662313103087687735486588167840114447628420990657249) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7a0ab95b8f53be0b
  have hBridge2 : q11EdgeS003G037082F00AtanP2 = N3.frac (94138016102047382919023722506688609416001) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_bdeeb0631fbfdfcc
  have hBridge3 : q11EdgeS003G037082F00AtanDown = N3.frac (-17516255057) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17516255057 : Int) * (-17516255057 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (306819191221878073249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G037082F00AtanDown * q11EdgeS003G037082F00AtanDown) = N3.frac (306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F00AtanDown ^ 2) = (q11EdgeS003G037082F00AtanDown * q11EdgeS003G037082F00AtanDown) := pow_two q11EdgeS003G037082F00AtanDown
  have hBridge10 : (q11EdgeS003G037082F00AtanDown ^ 2) = N3.frac (306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (94138016102047382919023722506688609416001 : Int) * (306819191221878073249 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (28883349963662313103087687735486588167840114447628420990657249 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082F00AtanP2 * (q11EdgeS003G037082F00AtanDown ^ 2)) = N3.frac (28883349963662313103087687735486588167840114447628420990657249) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28883349963662313103087687735486588167840114447628420990657249 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (28883349963662313103087687735486588167840114447628420990657249 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082F00AtanP2 * (q11EdgeS003G037082F00AtanDown ^ 2)) = q11EdgeS003G037082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F00AtanDown ^ 2) 2 q11EdgeS003G037082F00AtanP2 q11EdgeS003G037082F00AtanP3 q11EdgeS003G037082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_eedde326ffc1c12a : q11EdgeS003G037082F00AtanP4 = N3.frac (8861966075629332342392032148050279440451208278329889616492317663364817238274832001) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G037082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F00AtanP4_exact : (q11EdgeS003G037082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G037082F00AtanP4 := by
  have hBridge1 : q11EdgeS003G037082F00AtanP4 = N3.frac (8861966075629332342392032148050279440451208278329889616492317663364817238274832001) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_eedde326ffc1c12a
  have hBridge2 : q11EdgeS003G037082F00AtanP3 = N3.frac (28883349963662313103087687735486588167840114447628420990657249) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7a0ab95b8f53be0b
  have hBridge3 : q11EdgeS003G037082F00AtanDown = N3.frac (-17516255057) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17516255057 : Int) * (-17516255057 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (306819191221878073249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G037082F00AtanDown * q11EdgeS003G037082F00AtanDown) = N3.frac (306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F00AtanDown ^ 2) = (q11EdgeS003G037082F00AtanDown * q11EdgeS003G037082F00AtanDown) := pow_two q11EdgeS003G037082F00AtanDown
  have hBridge10 : (q11EdgeS003G037082F00AtanDown ^ 2) = N3.frac (306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28883349963662313103087687735486588167840114447628420990657249 : Int) * (306819191221878073249 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (8861966075629332342392032148050279440451208278329889616492317663364817238274832001 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082F00AtanP3 * (q11EdgeS003G037082F00AtanDown ^ 2)) = N3.frac (8861966075629332342392032148050279440451208278329889616492317663364817238274832001) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8861966075629332342392032148050279440451208278329889616492317663364817238274832001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (8861966075629332342392032148050279440451208278329889616492317663364817238274832001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082F00AtanP3 * (q11EdgeS003G037082F00AtanDown ^ 2)) = q11EdgeS003G037082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F00AtanDown ^ 2) 3 q11EdgeS003G037082F00AtanP3 q11EdgeS003G037082F00AtanP4 q11EdgeS003G037082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8683582977ac07a2 : q11EdgeS003G037082F00AtanP5 = N3.frac (2719021263960312523221496383749003022062235113153031487241307590902770539868173633211172252111047241249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G037082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F00AtanP5_exact : (q11EdgeS003G037082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G037082F00AtanP5 := by
  have hBridge1 : q11EdgeS003G037082F00AtanP5 = N3.frac (2719021263960312523221496383749003022062235113153031487241307590902770539868173633211172252111047241249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8683582977ac07a2
  have hBridge2 : q11EdgeS003G037082F00AtanP4 = N3.frac (8861966075629332342392032148050279440451208278329889616492317663364817238274832001) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_eedde326ffc1c12a
  have hBridge3 : q11EdgeS003G037082F00AtanDown = N3.frac (-17516255057) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17516255057 : Int) * (-17516255057 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (306819191221878073249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G037082F00AtanDown * q11EdgeS003G037082F00AtanDown) = N3.frac (306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F00AtanDown ^ 2) = (q11EdgeS003G037082F00AtanDown * q11EdgeS003G037082F00AtanDown) := pow_two q11EdgeS003G037082F00AtanDown
  have hBridge10 : (q11EdgeS003G037082F00AtanDown ^ 2) = N3.frac (306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8861966075629332342392032148050279440451208278329889616492317663364817238274832001 : Int) * (306819191221878073249 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (2719021263960312523221496383749003022062235113153031487241307590902770539868173633211172252111047241249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082F00AtanP4 * (q11EdgeS003G037082F00AtanDown ^ 2)) = N3.frac (2719021263960312523221496383749003022062235113153031487241307590902770539868173633211172252111047241249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2719021263960312523221496383749003022062235113153031487241307590902770539868173633211172252111047241249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (2719021263960312523221496383749003022062235113153031487241307590902770539868173633211172252111047241249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082F00AtanP4 * (q11EdgeS003G037082F00AtanDown ^ 2)) = q11EdgeS003G037082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F00AtanDown ^ 2) 4 q11EdgeS003G037082F00AtanP4 q11EdgeS003G037082F00AtanP5 q11EdgeS003G037082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5debf34f801195f7 : q11EdgeS003G037082F00AtanP6 = N3.frac (834247905123391743652563020127565842370540034829253545585732940495477271293850928671292506747838492761851244234944996248001) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G037082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F00AtanP6_exact : (q11EdgeS003G037082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G037082F00AtanP6 := by
  have hBridge1 : q11EdgeS003G037082F00AtanP6 = N3.frac (834247905123391743652563020127565842370540034829253545585732940495477271293850928671292506747838492761851244234944996248001) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_5debf34f801195f7
  have hBridge2 : q11EdgeS003G037082F00AtanP5 = N3.frac (2719021263960312523221496383749003022062235113153031487241307590902770539868173633211172252111047241249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8683582977ac07a2
  have hBridge3 : q11EdgeS003G037082F00AtanDown = N3.frac (-17516255057) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17516255057 : Int) * (-17516255057 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (306819191221878073249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G037082F00AtanDown * q11EdgeS003G037082F00AtanDown) = N3.frac (306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F00AtanDown ^ 2) = (q11EdgeS003G037082F00AtanDown * q11EdgeS003G037082F00AtanDown) := pow_two q11EdgeS003G037082F00AtanDown
  have hBridge10 : (q11EdgeS003G037082F00AtanDown ^ 2) = N3.frac (306819191221878073249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2719021263960312523221496383749003022062235113153031487241307590902770539868173633211172252111047241249 : Int) * (306819191221878073249 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (834247905123391743652563020127565842370540034829253545585732940495477271293850928671292506747838492761851244234944996248001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082F00AtanP5 * (q11EdgeS003G037082F00AtanDown ^ 2)) = N3.frac (834247905123391743652563020127565842370540034829253545585732940495477271293850928671292506747838492761851244234944996248001) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (834247905123391743652563020127565842370540034829253545585732940495477271293850928671292506747838492761851244234944996248001 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (834247905123391743652563020127565842370540034829253545585732940495477271293850928671292506747838492761851244234944996248001 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082F00AtanP5 * (q11EdgeS003G037082F00AtanDown ^ 2)) = q11EdgeS003G037082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F00AtanDown ^ 2) 5 q11EdgeS003G037082F00AtanP5 q11EdgeS003G037082F00AtanP6 q11EdgeS003G037082F00AtanP5_exact hBridge19
def q11EdgeS003G037082F00AtanSeries : QI := ⟨((-20945031463158608139939969723241336052466952233854116244324946367014541781315850159603670562582543218357929570410213049169558275370792380349530917184479 : Rat) / (6435 * 2 ^ 494)), ((-20945031462859252412955970941263332176634250648964620778137095927188348950423396129857048221657394976785047756017372179826827635674232710580195290111009 : Rat) / (6435 * 2 ^ 494))⟩
def q11EdgeS003G037082F00AtanShifted : QI := ⟨((5691966918670693317712236101947640204752834291020593678674673944694144063853426709581221016111348138137851390372973967675064807928566487631189158459343295371965151313 : Rat) / (613689422607421875 * 2 ^ 494)), ((5691966918699242104604388618745146408881640066709329686670652853354333252896720629459198792309344350653104401077157847379043514177120355238195747372020501483808049071 : Rat) / (613689422607421875 * 2 ^ 494))⟩
def q11EdgeS003G037082F00AtanPositive : QI := ⟨((43612511970281795652564467703733672605738784982893499356444772100414212038749959292645972947106878884746867343762163643339230124351746275143796652274991732555764512849 : Rat) / (613689422607421875 * 2 ^ 494)), ((43612511970310344439613561251166205450562439025564415248639909048512284738385274111236366872830696907929887305819578545187064192332848983519023614027483158323435358127 : Rat) / (613689422607421875 * 2 ^ 494))⟩
def q11EdgeS003G037082F00AtanValue : QI := ⟨((763861175019 : Rat) / 549755813888), ((190965293755 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_a6d2cce41cf9c2d4 : q11EdgeS003G037082F00AtanSeries.lo = N3.frac (-20945031463158608139939969723241336052466952233854116244324946367014541781315850159603670562582543218357929570410213049169558275370792380349530917184479) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G037082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9546d38fdfe936b9 : q11EdgeS003G037082F00AtanSeries.hi = N3.frac (-20945031462859252412955970941263332176634250648964620778137095927188348950423396129857048221657394976785047756017372179826827635674232710580195290111009) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G037082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F00AtanSeries_exact : atser q11EdgeS003G037082F00AtanRatio = q11EdgeS003G037082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G037082F00AtanRatio q11EdgeS003G037082F00AtanDown q11EdgeS003G037082F00AtanUp q11EdgeS003G037082F00AtanH0 q11EdgeS003G037082F00AtanP6 q11EdgeS003G037082F00AtanSeries
    q11EdgeS003G037082F00AtanDown_exact q11EdgeS003G037082F00AtanUp_exact q11EdgeS003G037082F00AtanH0_exact q11EdgeS003G037082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082F00AtanDown = N3.frac (-17516255057) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G037082F00AtanUp = N3.frac (-70065020227) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G037082F00AtanH0 = N3.frac (1217353570630201262423222786635671696014973721037645762170433332747461737703828333339997196003066395690639167572927539) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_549fb8efd08be348
  have hBridge7 : q11EdgeS003G037082F00AtanP6 = N3.frac (834247905123391743652563020127565842370540034829253545585732940495477271293850928671292506747838492761851244234944996248001) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_5debf34f801195f7
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-17516255057 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17516255056 rfl
  have hBridge11 : q11EdgeS003G037082F00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-17516255057 : Int) * (1217353570630201262423222786635671696014973721037645762170433332747461737703828333339997196003066395690639167572927539 : Int) * (((495 * 2 ^ 418 : Nat) : Int) : Int) = (-21323475637708269539848560210644716361914050188847769868992472160619090366968690612126607584854531941022921326561562421303314723 : Int) * 274877906944 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G037082F00AtanDown * q11EdgeS003G037082F00AtanH0) = N3.frac (-21323475637708269539848560210644716361914050188847769868992472160619090366968690612126607584854531941022921326561562421303314723) (((495 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G037082F00AtanDown) = N3.frac (17516255057) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-17516255057) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (17516255057 : Int) * (834247905123391743652563020127565842370540034829253545585732940495477271293850928671292506747838492761851244234944996248001 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (14612899086909266838746254652320667971523436752898868549401274646005383838929477262342673662048032622659034753512097386645893542391057 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G037082F00AtanDown) * q11EdgeS003G037082F00AtanP6) = N3.frac (14612899086909266838746254652320667971523436752898868549401274646005383838929477262342673662048032622659034753512097386645893542391057) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14612899086909266838746254652320667971523436752898868549401274646005383838929477262342673662048032622659034753512097386645893542391057 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (14612899086909266838746254652320667971523436752898868549401274646005383838929477262342673662048032622659034753512097386645893542391057 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G037082F00AtanDown) * q11EdgeS003G037082F00AtanP6) / (13 : Rat)) = N3.frac (14612899086909266838746254652320667971523436752898868549401274646005383838929477262342673662048032622659034753512097386645893542391057) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-21323475637708269539848560210644716361914050188847769868992472160619090366968690612126607584854531941022921326561562421303314723 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (14612899086909266838746254652320667971523436752898868549401274646005383838929477262342673662048032622659034753512097386645893542391057 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (-20945031463158608139939969723241336052466952233854116244324946367014541781315850159603670562582543218357929570410213049169558275370792380349530917184479 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G037082F00AtanDown * q11EdgeS003G037082F00AtanH0) - (((-q11EdgeS003G037082F00AtanDown) * q11EdgeS003G037082F00AtanP6) / (13 : Rat))) = N3.frac (-20945031463158608139939969723241336052466952233854116244324946367014541781315850159603670562582543218357929570410213049169558275370792380349530917184479) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-21323475637708269539848560210644716361914050188847769868992472160619090366968690612126607584854531941022921326561562421303314723 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (14612899086909266838746254652320667971523436752898868549401274646005383838929477262342673662048032622659034753512097386645893542391057 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (-20945031463158593673169873683067165693674846436392824436122560997134677874053950614273670022400053499111004142857916616725152298394379600914923950038049 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G037082F00AtanDown * q11EdgeS003G037082F00AtanH0) + (((-q11EdgeS003G037082F00AtanDown) * q11EdgeS003G037082F00AtanP6) / (13 : Rat))) = N3.frac (-20945031463158593673169873683067165693674846436392824436122560997134677874053950614273670022400053499111004142857916616725152298394379600914923950038049) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-70065020227 : Int) * 274877906944 - (-17516255057 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS003G037082F00AtanUp - q11EdgeS003G037082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-20945031463158593673169873683067165693674846436392824436122560997134677874053950614273670022400053499111004142857916616725152298394379600914923950038049 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 494 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (-20945031462859252412955970941263332176634250648964620778137095927188348950423396129857048221657394976785047756017372179826827635674232710580195290111009 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G037082F00AtanDown * q11EdgeS003G037082F00AtanH0) + (((-q11EdgeS003G037082F00AtanDown) * q11EdgeS003G037082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G037082F00AtanUp - q11EdgeS003G037082F00AtanDown)) = N3.frac (-20945031462859252412955970941263332176634250648964620778137095927188348950423396129857048221657394976785047756017372179826827635674232710580195290111009) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G037082F00AtanSeries.lo = N3.frac (-20945031463158608139939969723241336052466952233854116244324946367014541781315850159603670562582543218357929570410213049169558275370792380349530917184479) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a6d2cce41cf9c2d4
  have hBridge53 : q11EdgeS003G037082F00AtanSeries.hi = N3.frac (-20945031462859252412955970941263332176634250648964620778137095927188348950423396129857048221657394976785047756017372179826827635674232710580195290111009) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9546d38fdfe936b9
  have hInt54 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-20945031463158608139939969723241336052466952233854116244324946367014541781315850159603670562582543218357929570410213049169558275370792380349530917184479 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (-20945031463158608139939969723241336052466952233854116244324946367014541781315850159603670562582543218357929570410213049169558275370792380349530917184479 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G037082F00AtanDown * q11EdgeS003G037082F00AtanH0) - (((-q11EdgeS003G037082F00AtanDown) * q11EdgeS003G037082F00AtanP6) / (13 : Rat))) = q11EdgeS003G037082F00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-20945031462859252412955970941263332176634250648964620778137095927188348950423396129857048221657394976785047756017372179826827635674232710580195290111009 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (-20945031462859252412955970941263332176634250648964620778137095927188348950423396129857048221657394976785047756017372179826827635674232710580195290111009 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G037082F00AtanDown * q11EdgeS003G037082F00AtanH0) + (((-q11EdgeS003G037082F00AtanDown) * q11EdgeS003G037082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G037082F00AtanUp - q11EdgeS003G037082F00AtanDown)) = q11EdgeS003G037082F00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_5ae792327e2310a6 : q11EdgeS003G037082F00AtanShifted.lo = N3.frac (5691966918670693317712236101947640204752834291020593678674673944694144063853426709581221016111348138137851390372973967675064807928566487631189158459343295371965151313) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G037082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e2a7afe7597517f7 : q11EdgeS003G037082F00AtanShifted.hi = N3.frac (5691966918699242104604388618745146408881640066709329686670652853354333252896720629459198792309344350653104401077157847379043514177120355238195747372020501483808049071) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G037082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F00AtanShifted_exact : atanS q11EdgeS003G037082F00AtanReduced = q11EdgeS003G037082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G037082F00AtanReduced q11EdgeS003G037082F00AtanRatio q11EdgeS003G037082F00AtanIndex q11EdgeS003G037082F00AtanSeries q11EdgeS003G037082F00AtanShifted
    q11EdgeS003G037082F00AtanIndex_exact q11EdgeS003G037082F00AtanRatio_exact q11EdgeS003G037082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G037082F00AtanSeries.lo = N3.frac (-20945031463158608139939969723241336052466952233854116244324946367014541781315850159603670562582543218357929570410213049169558275370792380349530917184479) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a6d2cce41cf9c2d4
  have hBridge9 : q11EdgeS003G037082F00AtanSeries.hi = N3.frac (-20945031462859252412955970941263332176634250648964620778137095927188348950423396129857048221657394976785047756017372179826827635674232710580195290111009) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9546d38fdfe936b9
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (-20945031463158608139939969723241336052466952233854116244324946367014541781315850159603670562582543218357929570410213049169558275370792380349530917184479 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (5691966918670693317712236101947640204752834291020593678674673944694144063853426709581221016111348138137851390372973967675064807928566487631189158459343295371965151313 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G037082F00AtanSeries.lo) = N3.frac (5691966918670693317712236101947640204752834291020593678674673944694144063853426709581221016111348138137851390372973967675064807928566487631189158459343295371965151313) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (-20945031462859252412955970941263332176634250648964620778137095927188348950423396129857048221657394976785047756017372179826827635674232710580195290111009 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (5691966918699242104604388618745146408881640066709329686670652853354333252896720629459198792309344350653104401077157847379043514177120355238195747372020501483808049071 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G037082F00AtanSeries.hi) = N3.frac (5691966918699242104604388618745146408881640066709329686670652853354333252896720629459198792309344350653104401077157847379043514177120355238195747372020501483808049071) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G037082F00AtanShifted.lo = N3.frac (5691966918670693317712236101947640204752834291020593678674673944694144063853426709581221016111348138137851390372973967675064807928566487631189158459343295371965151313) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5ae792327e2310a6
  have hBridge21 : q11EdgeS003G037082F00AtanShifted.hi = N3.frac (5691966918699242104604388618745146408881640066709329686670652853354333252896720629459198792309344350653104401077157847379043514177120355238195747372020501483808049071) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e2a7afe7597517f7
  have hInt22 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (5691966918670693317712236101947640204752834291020593678674673944694144063853426709581221016111348138137851390372973967675064807928566487631189158459343295371965151313 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (5691966918670693317712236101947640204752834291020593678674673944694144063853426709581221016111348138137851390372973967675064807928566487631189158459343295371965151313 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G037082F00AtanSeries.lo) = q11EdgeS003G037082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (5691966918699242104604388618745146408881640066709329686670652853354333252896720629459198792309344350653104401077157847379043514177120355238195747372020501483808049071 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (5691966918699242104604388618745146408881640066709329686670652853354333252896720629459198792309344350653104401077157847379043514177120355238195747372020501483808049071 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G037082F00AtanSeries.hi) = q11EdgeS003G037082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G037082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_61d18dbbf848daa4 : q11EdgeS003G037082F00AtanPositive.lo = N3.frac (43612511970281795652564467703733672605738784982893499356444772100414212038749959292645972947106878884746867343762163643339230124351746275143796652274991732555764512849) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G037082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bfb62ce3e36e1004 : q11EdgeS003G037082F00AtanPositive.hi = N3.frac (43612511970310344439613561251166205450562439025564415248639909048512284738385274111236366872830696907929887305819578545187064192332848983519023614027483158323435358127) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G037082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F00AtanPositive_exact : atanP q11EdgeS003G037082F00AtanMagnitude = q11EdgeS003G037082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G037082F00AtanMagnitude q11EdgeS003G037082F00AtanReduced q11EdgeS003G037082F00AtanShifted q11EdgeS003G037082F00AtanPositive
    q11EdgeS003G037082F00AtanReduced_exact q11EdgeS003G037082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082F00AtanMagnitude = N3.frac (14627969550571795104501) (2682114490150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt7 : (1 : Int) * 2682114490150000000000 < (14627969550571795104501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11945855060421795104500 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G037082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G037082F00AtanShifted.lo = N3.frac (5691966918670693317712236101947640204752834291020593678674673944694144063853426709581221016111348138137851390372973967675064807928566487631189158459343295371965151313) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5ae792327e2310a6
  have hBridge24 : q11EdgeS003G037082F00AtanShifted.hi = N3.frac (5691966918699242104604388618745146408881640066709329686670652853354333252896720629459198792309344350653104401077157847379043514177120355238195747372020501483808049071) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e2a7afe7597517f7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) - (5691966918699242104604388618745146408881640066709329686670652853354333252896720629459198792309344350653104401077157847379043514177120355238195747372020501483808049071 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (43612511970281795652564467703733672605738784982893499356444772100414212038749959292645972947106878884746867343762163643339230124351746275143796652274991732555764512849 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G037082F00AtanShifted.hi) = N3.frac (43612511970281795652564467703733672605738784982893499356444772100414212038749959292645972947106878884746867343762163643339230124351746275143796652274991732555764512849) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) - (5691966918670693317712236101947640204752834291020593678674673944694144063853426709581221016111348138137851390372973967675064807928566487631189158459343295371965151313 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (43612511970310344439613561251166205450562439025564415248639909048512284738385274111236366872830696907929887305819578545187064192332848983519023614027483158323435358127 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G037082F00AtanShifted.lo) = N3.frac (43612511970310344439613561251166205450562439025564415248639909048512284738385274111236366872830696907929887305819578545187064192332848983519023614027483158323435358127) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G037082F00AtanPositive.lo = N3.frac (43612511970281795652564467703733672605738784982893499356444772100414212038749959292645972947106878884746867343762163643339230124351746275143796652274991732555764512849) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_61d18dbbf848daa4
  have hBridge46 : q11EdgeS003G037082F00AtanPositive.hi = N3.frac (43612511970310344439613561251166205450562439025564415248639909048512284738385274111236366872830696907929887305819578545187064192332848983519023614027483158323435358127) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bfb62ce3e36e1004
  have hInt47 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (43612511970281795652564467703733672605738784982893499356444772100414212038749959292645972947106878884746867343762163643339230124351746275143796652274991732555764512849 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (43612511970281795652564467703733672605738784982893499356444772100414212038749959292645972947106878884746867343762163643339230124351746275143796652274991732555764512849 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G037082F00AtanShifted.hi) = q11EdgeS003G037082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (43612511970310344439613561251166205450562439025564415248639909048512284738385274111236366872830696907929887305819578545187064192332848983519023614027483158323435358127 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (43612511970310344439613561251166205450562439025564415248639909048512284738385274111236366872830696907929887305819578545187064192332848983519023614027483158323435358127 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G037082F00AtanShifted.lo) = q11EdgeS003G037082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G037082F00AtanValue_exact : atanI q11EdgeS003G037082F00AtanArgument = q11EdgeS003G037082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G037082F00AtanArgument q11EdgeS003G037082F00AtanMagnitude q11EdgeS003G037082F00AtanPositive q11EdgeS003G037082F00AtanValue
    q11EdgeS003G037082F00AtanMagnitude_exact q11EdgeS003G037082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082F00AtanArgument = N3.frac (14627969550571795104501) (2682114490150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt7 : (0 : Int) * 2682114490150000000000 ≤ (14627969550571795104501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14627969550571795104501 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G037082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G037082F00AtanPositive.lo = N3.frac (43612511970281795652564467703733672605738784982893499356444772100414212038749959292645972947106878884746867343762163643339230124351746275143796652274991732555764512849) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_61d18dbbf848daa4
  have hBridge10 : q11EdgeS003G037082F00AtanPositive.hi = N3.frac (43612511970310344439613561251166205450562439025564415248639909048512284738385274111236366872830696907929887305819578545187064192332848983519023614027483158323435358127) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bfb62ce3e36e1004
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1527722350038 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) ≤ (43612511970281795652564467703733672605738784982893499356444772100414212038749959292645972947106878884746867343762163643339230124351746275143796652274991732555764512849 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19091875557310098941692288160826229396879526547073401863547146048044138791466265350960073627805585333455856479945761802737966985379920041108812287331092214739657293824 rfl
  have hInt13 : (43612511970281795652564467703733672605738784982893499356444772100414212038749959292645972947106878884746867343762163643339230124351746275143796652274991732555764512849 : Int) * 1099511627776 < ((1527722350038 : Int)+1) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12296330569695229197277365235609747442952081340503300254857033694439091113698096782593316642840619095315215866564006350906107582582923890056777216668907785260342706175 rfl
  have hBridge14 : (rdn q11EdgeS003G037082F00AtanPositive.lo) = N3.frac (1527722350038) 1099511627776 := root129_rdn_cert (1527722350038 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1527722350040 : Int)-1) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) < (43612511970310344439613561251166205450562439025564415248639909048512284738385274111236366872830696907929887305819578545187064192332848983519023614027483158323435358127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19093392749684004765565088515030124682429613979759059379695707569972626648840074287064677040728164149934800834747299994943973310505101019867963952625933702531280535551 rfl
  have hInt17 : (43612511970310344439613561251166205450562439025564415248639909048512284738385274111236366872830696907929887305819578545187064192332848983519023614027483158323435358127 : Int) * 1099511627776 ≤ (1527722350040 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12294813377321323373404564881405852157401993907817642738708472172510603256324287846488713229918040278836271511762468158700101257457742911297625551374066297468719464448 rfl
  have hBridge18 : (rup q11EdgeS003G037082F00AtanPositive.hi) = N3.frac (1527722350040) 1099511627776 := root129_rup_cert (1527722350040 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G037082F00AtanValue.lo = N3.frac (763861175019) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G037082F00AtanValue.hi = N3.frac (190965293755) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1527722350038 : Int) * 549755813888 = (763861175019 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G037082F00AtanPositive.lo) = q11EdgeS003G037082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1527722350040 : Int) * 137438953472 = (190965293755 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G037082F00AtanPositive.hi) = q11EdgeS003G037082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G037082F00 : EV := ⟨⟨((444261071465 : Rat) / 549755813888), ((444261071467 : Rat) / 549755813888)⟩, ⟨((2279534141083 : Rat) / 2199023255552), ((2279534141085 : Rat) / 2199023255552)⟩, ⟨((763861175019 : Rat) / 549755813888), ((190965293755 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS003G037082F00AtU_exact : edge q11EdgeS003G037082F00U q11EdgeS003G037082Y = q11EdgeS003G037082F00 := by
  refine q11Edge082_exact q11EdgeS003G037082F00U q11EdgeS003G037082Y q11EdgeS003G037082F00LogArgument q11EdgeS003G037082F00AtanArgument q11EdgeS003G037082F00LogValue q11EdgeS003G037082F00AtanValue q11EdgeS003G037082F00
    q11EdgeS003G037082F00LogArgument_exact q11EdgeS003G037082F00AtanArgument_exact q11EdgeS003G037082F00LogValue_exact q11EdgeS003G037082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082F00U = N3.frac (14627969550571795104501) (5274355490485406245000) := rfl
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
  have hInt17 : 0 < (5274355490485406245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5274355490485406244999 rfl
  have hInt18 : (0 : Int) * 5274355490485406245000 ≤ (14627969550571795104501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14627969550571795104501 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G037082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1054871098097081249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1054871098097081248 rfl
  have hInt22 : (0 : Int) * 1054871098097081249 ≤ (536422898030000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 536422898030000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G037082F00LogValue.lo = N3.frac (2279534141083) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G037082F00LogValue.hi = N3.frac (2279534141085) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2279534141083 : Int) * (2199023255552 : Int) = (2279534141083 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F00LogValue.lo) = N3.frac (2279534141083) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2279534141085 : Int) * (2199023255552 : Int) = (2279534141085 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F00LogValue.hi) = N3.frac (2279534141085) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G037082F00AtanValue.lo = N3.frac (763861175019) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G037082F00AtanValue.hi = N3.frac (190965293755) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2279534141083 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (80510885531 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F00LogValue.lo) - (1 : Rat)) = N3.frac (80510885531) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11598430381625783801625171722240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14627969550571795104501 : Int) * (80510885531 : Int) * (11598430381625783801625171722240000 : Int) = (1177710782037039311255666193875031 : Int) * 5274355490485406245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F00LogValue.lo) - (1 : Rat))) = N3.frac (1177710782037039311255666193875031) (11598430381625783801625171722240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4530636867822571797509832704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (536422898030000000 : Int) * (763861175019 : Int) * (4530636867822571797509832704 : Int) = (3201192384346039221191953125 : Int) * 1054871098097081249 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G037082Y * q11EdgeS003G037082F00AtanValue.lo) = N3.frac (3201192384346039221191953125) (4530636867822571797509832704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11598430381625783801625171722240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4530636867822571797509832704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11598430381625783801625171722240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1177710782037039311255666193875031 : Int) * 4530636867822571797509832704 + (3201192384346039221191953125 : Int) * 11598430381625783801625171722240000) * (11598430381625783801625171722240000 : Int) = (9372763285962899717507066193875031 : Int) * 11598430381625783801625171722240000 * 4530636867822571797509832704 := rfl
  have hBridge57 : ((q11EdgeS003G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082F00AtanValue.lo)) = N3.frac (9372763285962899717507066193875031) (11598430381625783801625171722240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2279534141085 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (80510885533 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F00LogValue.hi) - (1 : Rat)) = N3.frac (80510885533) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11598430381625783801625171722240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14627969550571795104501 : Int) * (80510885533 : Int) * (11598430381625783801625171722240000 : Int) = (1177710782066295250356809784084033 : Int) * 5274355490485406245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F00LogValue.hi) - (1 : Rat))) = N3.frac (1177710782066295250356809784084033) (11598430381625783801625171722240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1132659216955642949377458176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (536422898030000000 : Int) * (190965293755 : Int) * (1132659216955642949377458176 : Int) = (800298096087557506270703125 : Int) * 1054871098097081249 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS003G037082Y * q11EdgeS003G037082F00AtanValue.hi) = N3.frac (800298096087557506270703125) (1132659216955642949377458176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11598430381625783801625171722240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1132659216955642949377458176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11598430381625783801625171722240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1177710782066295250356809784084033 : Int) * 1132659216955642949377458176 + (800298096087557506270703125 : Int) * 11598430381625783801625171722240000) * (11598430381625783801625171722240000 : Int) = (9372763286002884114568809784084033 : Int) * 11598430381625783801625171722240000 * 1132659216955642949377458176 := rfl
  have hBridge77 : ((q11EdgeS003G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082F00AtanValue.hi)) = N3.frac (9372763286002884114568809784084033) (11598430381625783801625171722240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11598430381625783801625171722240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (888522142930 : Int) * 11598430381625783801625171722240000 ≤ (9372763285962899717507066193875031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1639319180365320335792596169261056 rfl
  have hInt80 : (9372763285962899717507066193875031 : Int) * 1099511627776 < ((888522142930 : Int)+1) * 11598430381625783801625171722240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9959111201260463465832575552978943 rfl
  have hBridge81 : (rdn ((q11EdgeS003G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082F00AtanValue.lo))) = N3.frac (888522142930) 1099511627776 := root129_rdn_cert (888522142930 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11598430381625783801625171722240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((888522142934 : Int)-1) * 11598430381625783801625171722240000 < (9372763286002884114568809784084033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10807337534487575378351166070980607 rfl
  have hInt84 : (9372763286002884114568809784084033 : Int) * 1099511627776 ≤ (888522142934 : Int) * 11598430381625783801625171722240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 791092847138208423274005651259392 rfl
  have hBridge85 : (rup ((q11EdgeS003G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082F00AtanValue.hi))) = N3.frac (888522142934) 1099511627776 := root129_rup_cert (888522142934 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G037082F00.g.lo = N3.frac (444261071465) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (888522142930 : Int) * 549755813888 = (444261071465 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082F00AtanValue.lo))) = q11EdgeS003G037082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G037082F00.g.hi = N3.frac (444261071467) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (888522142934 : Int) * 549755813888 = (444261071467 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082F00AtanValue.hi))) = q11EdgeS003G037082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G037082F00.l.lo = N3.frac (2279534141083) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2279534141083 : Int) * 2199023255552 = (2279534141083 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F00LogValue.lo) = q11EdgeS003G037082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G037082F00.l.hi = N3.frac (2279534141085) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2279534141085 : Int) * 2199023255552 = (2279534141085 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F00LogValue.hi) = q11EdgeS003G037082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G037082F00.a.lo = N3.frac (763861175019) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (763861175019 : Int) * 549755813888 = (763861175019 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G037082F00AtanValue.lo = q11EdgeS003G037082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G037082F00.a.hi = N3.frac (190965293755) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (190965293755 : Int) * 137438953472 = (190965293755 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS003G037082F00AtanValue.hi = q11EdgeS003G037082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G037082F00_exact : edge (q11EdgeS003G037082X + frequencyEdge 0) q11EdgeS003G037082Y = q11EdgeS003G037082F00 := by
  rw [q11EdgeS003G037082F00U_exact]
  exact q11EdgeS003G037082F00AtU_exact

end Li2Lean.P0.Q11Data
end
