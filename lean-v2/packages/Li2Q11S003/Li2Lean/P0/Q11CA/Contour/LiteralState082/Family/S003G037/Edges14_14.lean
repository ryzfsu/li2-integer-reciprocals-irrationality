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
def q11EdgeS003G037082E0U : Rat := ((11990791805329091982001 : Rat) / 5274355490485406245000)
def q11EdgeS003G037082E0LogArgument : Rat := ((150972826257019899353868398136227346507964001 : Rat) / 27818825840013550286627689322685000025000000)
def q11EdgeS003G037082E0AtanArgument : Rat := ((11990791805329091982001 : Rat) / 2682114490150000000000)
theorem q11EdgeS003G037082E0U_exact : q11EdgeS003G037082X = q11EdgeS003G037082E0U := by
  have hBridge1 : q11EdgeS003G037082X = N3.frac (11990791805329091982001) (5274355490485406245000) := rfl
  have hBridge2 : q11EdgeS003G037082E0U = N3.frac (11990791805329091982001) (5274355490485406245000) := rfl
  have hInt3 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11990791805329091982001 : Int) * 5274355490485406245000 = (11990791805329091982001 : Int) * 5274355490485406245000 := rfl
  have hBridge6 : q11EdgeS003G037082X = q11EdgeS003G037082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS003G037082E0LogArgument_exact : q11EdgeS003G037082E0U ^ 2 + q11EdgeS003G037082Y ^ 2 = q11EdgeS003G037082E0LogArgument := by
  have hBridge1 : q11EdgeS003G037082E0U = N3.frac (11990791805329091982001) (5274355490485406245000) := rfl
  have hInt2 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11990791805329091982001 : Int) * (11990791805329091982001 : Int) * (27818825840013550286627689322685000025000000 : Int) = (143779088118747304906845898136227346507964001 : Int) * 5274355490485406245000 * 5274355490485406245000 := rfl
  have hBridge6 : (q11EdgeS003G037082E0U * q11EdgeS003G037082E0U) = N3.frac (143779088118747304906845898136227346507964001) (27818825840013550286627689322685000025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082E0U ^ 2) = (q11EdgeS003G037082E0U * q11EdgeS003G037082E0U) := pow_two q11EdgeS003G037082E0U
  have hBridge8 : (q11EdgeS003G037082E0U ^ 2) = N3.frac (143779088118747304906845898136227346507964001) (27818825840013550286627689322685000025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((143779088118747304906845898136227346507964001 : Int) * 1112753033600542011465107572907400001 + (287749525530903777880900000000000000 : Int) * 27818825840013550286627689322685000025000000) * (27818825840013550286627689322685000025000000 : Int) = (150972826257019899353868398136227346507964001 : Int) * 27818825840013550286627689322685000025000000 * 1112753033600542011465107572907400001 := rfl
  have hBridge21 : ((q11EdgeS003G037082E0U ^ 2) + (q11EdgeS003G037082Y ^ 2)) = N3.frac (150972826257019899353868398136227346507964001) (27818825840013550286627689322685000025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G037082E0LogArgument = N3.frac (150972826257019899353868398136227346507964001) (27818825840013550286627689322685000025000000) := rfl
  have hInt23 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (150972826257019899353868398136227346507964001 : Int) * 27818825840013550286627689322685000025000000 = (150972826257019899353868398136227346507964001 : Int) * 27818825840013550286627689322685000025000000 := rfl
  have hBridge26 : ((q11EdgeS003G037082E0U ^ 2) + (q11EdgeS003G037082Y ^ 2)) = q11EdgeS003G037082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G037082E0AtanArgument_exact : q11EdgeS003G037082E0U / q11EdgeS003G037082Y = q11EdgeS003G037082E0AtanArgument := by
  have hBridge1 : q11EdgeS003G037082E0U = N3.frac (11990791805329091982001) (5274355490485406245000) := rfl
  have hBridge2 : q11EdgeS003G037082Y = N3.frac (536422898030000000) (1054871098097081249) := rfl
  have hInt3 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (536422898030000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11990791805329091982001 : Int) * 1054871098097081249 * (2682114490150000000000 : Int) = (11990791805329091982001 : Int) * 5274355490485406245000 * (536422898030000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G037082E0U / q11EdgeS003G037082Y) = N3.frac (11990791805329091982001) (2682114490150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G037082E0AtanArgument = N3.frac (11990791805329091982001) (2682114490150000000000) := rfl
  have hInt10 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11990791805329091982001 : Int) * 2682114490150000000000 = (11990791805329091982001 : Int) * 2682114490150000000000 := rfl
  have hBridge13 : (q11EdgeS003G037082E0U / q11EdgeS003G037082Y) = q11EdgeS003G037082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G037082E0LogK : Int := 3
def q11EdgeS003G037082E0LogDown : Rat := ((186470372283 : Rat) / 274877906944)
def q11EdgeS003G037082E0LogUp : Rat := ((745881489133 : Rat) / 1099511627776)
def q11EdgeS003G037082E0LogY : Rat := ((-88407534661 : Rat) / 461348279227)
theorem q11EdgeS003G037082E0LogK_exact : logRed q11EdgeS003G037082E0LogArgument = q11EdgeS003G037082E0LogK := by
  have hBridge1 : q11EdgeS003G037082E0LogArgument = N3.frac (150972826257019899353868398136227346507964001) (27818825840013550286627689322685000025000000) := rfl
  have hInt2 : (27818825840013550286627689322685000025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10910119155124471281974751010760634988036001 : Int) * 150972826257019899353868398136227346507964001 + (-59209239567574403284636480329252328361068008 : Int) * 27818825840013550286627689322685000025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G037082E0LogArgument.num = (150972826257019899353868398136227346507964001 : Int) ∧ q11EdgeS003G037082E0LogArgument.den = (27818825840013550286627689322685000025000000 : Nat) := N3.canonical hInt2 (10910119155124471281974751010760634988036001) (-59209239567574403284636480329252328361068008) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 150972826257019899353868398136227346507964001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (150972826257019899353868398136227346507964001 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 150972826257019899353868398136227346507964001 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 27818825840013550286627689322685000025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (27818825840013550286627689322685000025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 27818825840013550286627689322685000025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (111275303360054201146510757290740000100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (150972826257019899353868398136227346507964001 : Int) * 1 * (111275303360054201146510757290740000100000000 : Int) = (150972826257019899353868398136227346507964001 : Int) * 27818825840013550286627689322685000025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G037082E0LogArgument / pow2z (2 : Int)) = N3.frac (150972826257019899353868398136227346507964001) (111275303360054201146510757290740000100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (111275303360054201146510757290740000100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111275303360054201146510757290740000099999999 rfl
  have hInt41 : (4 : Int) * 111275303360054201146510757290740000100000000 < (150972826257019899353868398136227346507964001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7817265330842893475562165245722039123892002 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G037082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G037082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G037082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 150972826257019899353868398136227346507964001 : Int) - (Nat.log2 27818825840013550286627689322685000025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G037082E0LogArgument (2) he hBridge42
theorem q11EdgeS003G037082E0LogDown_exact : rdn (q11EdgeS003G037082E0LogArgument / pow2z q11EdgeS003G037082E0LogK) = q11EdgeS003G037082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G037082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G037082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G037082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082E0LogArgument = N3.frac (150972826257019899353868398136227346507964001) (27818825840013550286627689322685000025000000) := rfl
  have hInt10 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (222550606720108402293021514581480000200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (150972826257019899353868398136227346507964001 : Int) * 1 * (222550606720108402293021514581480000200000000 : Int) = (150972826257019899353868398136227346507964001 : Int) * 27818825840013550286627689322685000025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082E0LogArgument / pow2z q11EdgeS003G037082E0LogK) = N3.frac (150972826257019899353868398136227346507964001) (222550606720108402293021514581480000200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (222550606720108402293021514581480000200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (745881489132 : Int) * 222550606720108402293021514581480000200000000 ≤ (150972826257019899353868398136227346507964001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 174641454611322369500620056925030260719691776 rfl
  have hInt18 : (150972826257019899353868398136227346507964001 : Int) * 1099511627776 < ((745881489132 : Int)+1) * 222550606720108402293021514581480000200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47909152108786032792401457656449739480308223 rfl
  have hBridge19 : (rdn (q11EdgeS003G037082E0LogArgument / pow2z q11EdgeS003G037082E0LogK)) = N3.frac (745881489132) 1099511627776 := root129_rdn_cert (745881489132 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G037082E0LogDown = N3.frac (186470372283) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (745881489132 : Int) * 274877906944 = (186470372283 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G037082E0LogArgument / pow2z q11EdgeS003G037082E0LogK)) = q11EdgeS003G037082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G037082E0LogUp_exact : rup (q11EdgeS003G037082E0LogArgument / pow2z q11EdgeS003G037082E0LogK) = q11EdgeS003G037082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G037082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G037082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G037082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082E0LogArgument = N3.frac (150972826257019899353868398136227346507964001) (27818825840013550286627689322685000025000000) := rfl
  have hInt10 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (222550606720108402293021514581480000200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (150972826257019899353868398136227346507964001 : Int) * 1 * (222550606720108402293021514581480000200000000 : Int) = (150972826257019899353868398136227346507964001 : Int) * 27818825840013550286627689322685000025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082E0LogArgument / pow2z q11EdgeS003G037082E0LogK) = N3.frac (150972826257019899353868398136227346507964001) (222550606720108402293021514581480000200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (222550606720108402293021514581480000200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((745881489133 : Int)-1) * 222550606720108402293021514581480000200000000 < (150972826257019899353868398136227346507964001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174641454611322369500620056925030260719691775 rfl
  have hInt18 : (150972826257019899353868398136227346507964001 : Int) * 1099511627776 ≤ (745881489133 : Int) * 222550606720108402293021514581480000200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47909152108786032792401457656449739480308224 rfl
  have hBridge19 : (rup (q11EdgeS003G037082E0LogArgument / pow2z q11EdgeS003G037082E0LogK)) = N3.frac (745881489133) 1099511627776 := root129_rup_cert (745881489133 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G037082E0LogUp = N3.frac (745881489133) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (745881489133 : Int) * 1099511627776 = (745881489133 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G037082E0LogArgument / pow2z q11EdgeS003G037082E0LogK)) = q11EdgeS003G037082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G037082E0LogY_exact : logCoordinate q11EdgeS003G037082E0LogDown = q11EdgeS003G037082E0LogY := by
  have hBridge1 : q11EdgeS003G037082E0LogDown = N3.frac (186470372283) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186470372283 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-88407534661 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G037082E0LogDown - (1 : Rat)) = N3.frac (-88407534661) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((186470372283 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (461348279227 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G037082E0LogDown + (1 : Rat)) = N3.frac (461348279227) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (461348279227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (461348279227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-88407534661 : Int) * 274877906944 * (461348279227 : Int) = (-88407534661 : Int) * 274877906944 * (461348279227 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G037082E0LogDown - (1 : Rat)) / (q11EdgeS003G037082E0LogDown + (1 : Rat))) = N3.frac (-88407534661) (461348279227) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G037082E0LogDown = ((q11EdgeS003G037082E0LogDown - (1 : Rat)) / (q11EdgeS003G037082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G037082E0LogDown = N3.frac (-88407534661) (461348279227) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G037082E0LogY = N3.frac (-88407534661) (461348279227) := rfl
  have hInt23 : (461348279227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (461348279227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-88407534661 : Int) * 461348279227 = (-88407534661 : Int) * 461348279227 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G037082E0LogDown = q11EdgeS003G037082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G037082E0LogH0 : Rat := ((1532480022771970367009591594758859689581398706362142566633879567467252633511279807899825335015893116896418076410235484172 : Rat) / 1513534377808159255774681411261163883772251256619749468602691457695414300913474083471746674297494624616980770862894318785)
def q11EdgeS003G037082E0LogH1 : Rat := ((2423990059710483108055186233889824895459287535634596420945993305941226467476546353558131797942147 : Rat) / 7111062236385570345412793041342023271996592702686703962331255853658718041138974028666656378178665)
def q11EdgeS003G037082E0LogH2 : Rat := ((6862425894174358364248140053998825814358218446774743493890984242398982752 : Rat) / 33410014910251580203144282414886559086743763332950404635414645675083170385)
def q11EdgeS003G037082E0LogH3 : Rat := ((4616821927868751628123618640894045264263609297535 : Rat) / 31394159105843877497583017143517745614002617027813)
def q11EdgeS003G037082E0LogH4 : Rat := ((2411607611866376804357108 : Rat) / 21071381239825682012035371)
def q11EdgeS003G037082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G037082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G037082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G037082E0LogP1 : Rat := ((7815892184835916384921 : Rat) / 212842234745713959717529)
def q11EdgeS003G037082E0LogP2 : Rat := ((61088170644979154535461914917507393436176241 : Rat) / 45301816891549606778619072357168464089469865841)
def q11EdgeS003G037082E0LogP3 : Rat := ((477458555530015415543633059412105366134741647131858431518150861961 : Rat) / 9642139945238551285178725083661344613778863876753363531144197886026889)
def q11EdgeS003G037082E0LogP4 : Rat := ((3731764592750092893435246759291717305119295861882076668951978704416848727149139212890081 : Rat) / 2052254613675489277175409247140555056853273507268890032418832858198764225436933341606538637281)
def q11EdgeS003G037082E0LogP5 : Rat := ((29167069716122837278822335513126787025048160710620884690056026279500589964781215179796924896282943914058868601 : Rat) / 436806458241893003109576164866136762993434706095165791804528559219455786699415319905265995468252416916877567348598649)
def q11EdgeS003G037082E0LogP6 : Rat := ((227966672248808814147291500708155983724469630872823805213316594659521689573633041686443584105878126484616460161430402132927276765521 : Rat) / 92970862723564892776562649902349456927625796745941634832198474458753227357148940275718915206148905997499786831704226346304741669914031018321)
theorem q11EdgeS003G037082E0LogH6_exact : hsum (q11EdgeS003G037082E0LogY ^ 2) 6 0 = q11EdgeS003G037082E0LogH6 := by
  have hBridge1 : q11EdgeS003G037082E0LogY = N3.frac (-88407534661) (461348279227) := rfl
  have hInt2 : (461348279227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (461348279227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (212842234745713959717529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88407534661 : Int) * (-88407534661 : Int) * (212842234745713959717529 : Int) = (7815892184835916384921 : Int) * 461348279227 * 461348279227 := rfl
  have hBridge6 : (q11EdgeS003G037082E0LogY * q11EdgeS003G037082E0LogY) = N3.frac (7815892184835916384921) (212842234745713959717529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082E0LogY ^ 2) = (q11EdgeS003G037082E0LogY * q11EdgeS003G037082E0LogY) := pow_two q11EdgeS003G037082E0LogY
  have hBridge8 : (q11EdgeS003G037082E0LogY ^ 2) = N3.frac (7815892184835916384921) (212842234745713959717529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G037082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G037082E0LogH5_exact : hsum (q11EdgeS003G037082E0LogY ^ 2) 5 1 = q11EdgeS003G037082E0LogH5 := by
  have hBridge1 : q11EdgeS003G037082E0LogY = N3.frac (-88407534661) (461348279227) := rfl
  have hInt2 : (461348279227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (461348279227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (212842234745713959717529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88407534661 : Int) * (-88407534661 : Int) * (212842234745713959717529 : Int) = (7815892184835916384921 : Int) * 461348279227 * 461348279227 := rfl
  have hBridge6 : (q11EdgeS003G037082E0LogY * q11EdgeS003G037082E0LogY) = N3.frac (7815892184835916384921) (212842234745713959717529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082E0LogY ^ 2) = (q11EdgeS003G037082E0LogY * q11EdgeS003G037082E0LogY) := pow_two q11EdgeS003G037082E0LogY
  have hBridge8 : (q11EdgeS003G037082E0LogY ^ 2) = N3.frac (7815892184835916384921) (212842234745713959717529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (212842234745713959717529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7815892184835916384921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 212842234745713959717529 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G037082E0LogY ^ 2) * q11EdgeS003G037082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G037082E0LogY ^ 2) * q11EdgeS003G037082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G037082E0LogY ^ 2) * q11EdgeS003G037082E0LogH6)) = q11EdgeS003G037082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082E0LogY ^ 2) 5 0 q11EdgeS003G037082E0LogH6 q11EdgeS003G037082E0LogH5 q11EdgeS003G037082E0LogH6_exact hBridge32
theorem q11EdgeS003G037082E0LogH4_exact : hsum (q11EdgeS003G037082E0LogY ^ 2) 4 2 = q11EdgeS003G037082E0LogH4 := by
  have hBridge1 : q11EdgeS003G037082E0LogY = N3.frac (-88407534661) (461348279227) := rfl
  have hInt2 : (461348279227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (461348279227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (212842234745713959717529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88407534661 : Int) * (-88407534661 : Int) * (212842234745713959717529 : Int) = (7815892184835916384921 : Int) * 461348279227 * 461348279227 := rfl
  have hBridge6 : (q11EdgeS003G037082E0LogY * q11EdgeS003G037082E0LogY) = N3.frac (7815892184835916384921) (212842234745713959717529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082E0LogY ^ 2) = (q11EdgeS003G037082E0LogY * q11EdgeS003G037082E0LogY) := pow_two q11EdgeS003G037082E0LogY
  have hBridge8 : (q11EdgeS003G037082E0LogY ^ 2) = N3.frac (7815892184835916384921) (212842234745713959717529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082E0LogH4 = N3.frac (2411607611866376804357108) (21071381239825682012035371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (212842234745713959717529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2341264582202853556892819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7815892184835916384921 : Int) * (1 : Int) * (2341264582202853556892819 : Int) = (7815892184835916384921 : Int) * 212842234745713959717529 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G037082E0LogY ^ 2) * q11EdgeS003G037082E0LogH5) = N3.frac (7815892184835916384921) (2341264582202853556892819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2341264582202853556892819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21071381239825682012035371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2341264582202853556892819 + (7815892184835916384921 : Int) * 9) * (21071381239825682012035371 : Int) = (2411607611866376804357108 : Int) * 9 * 2341264582202853556892819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G037082E0LogY ^ 2) * q11EdgeS003G037082E0LogH5)) = N3.frac (2411607611866376804357108) (21071381239825682012035371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21071381239825682012035371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21071381239825682012035371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2411607611866376804357108 : Int) * 21071381239825682012035371 = (2411607611866376804357108 : Int) * 21071381239825682012035371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G037082E0LogY ^ 2) * q11EdgeS003G037082E0LogH5)) = q11EdgeS003G037082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082E0LogY ^ 2) 4 1 q11EdgeS003G037082E0LogH5 q11EdgeS003G037082E0LogH4 q11EdgeS003G037082E0LogH5_exact hBridge32
theorem q11EdgeS003G037082E0LogH3_exact : hsum (q11EdgeS003G037082E0LogY ^ 2) 3 3 = q11EdgeS003G037082E0LogH3 := by
  have hBridge1 : q11EdgeS003G037082E0LogY = N3.frac (-88407534661) (461348279227) := rfl
  have hInt2 : (461348279227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (461348279227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (212842234745713959717529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88407534661 : Int) * (-88407534661 : Int) * (212842234745713959717529 : Int) = (7815892184835916384921 : Int) * 461348279227 * 461348279227 := rfl
  have hBridge6 : (q11EdgeS003G037082E0LogY * q11EdgeS003G037082E0LogY) = N3.frac (7815892184835916384921) (212842234745713959717529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082E0LogY ^ 2) = (q11EdgeS003G037082E0LogY * q11EdgeS003G037082E0LogY) := pow_two q11EdgeS003G037082E0LogY
  have hBridge8 : (q11EdgeS003G037082E0LogY ^ 2) = N3.frac (7815892184835916384921) (212842234745713959717529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082E0LogH3 = N3.frac (4616821927868751628123618640894045264263609297535) (31394159105843877497583017143517745614002617027813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082E0LogH4 = N3.frac (2411607611866376804357108) (21071381239825682012035371) := rfl
  have hInt19 : (212842234745713959717529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21071381239825682012035371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4484879872263411071083288163359677944857516718259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7815892184835916384921 : Int) * (2411607611866376804357108 : Int) * (4484879872263411071083288163359677944857516718259 : Int) = (18848865086477222434332925362052474200870368468 : Int) * 212842234745713959717529 * 21071381239825682012035371 := rfl
  have hBridge23 : ((q11EdgeS003G037082E0LogY ^ 2) * q11EdgeS003G037082E0LogH4) = N3.frac (18848865086477222434332925362052474200870368468) (4484879872263411071083288163359677944857516718259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4484879872263411071083288163359677944857516718259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31394159105843877497583017143517745614002617027813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4484879872263411071083288163359677944857516718259 + (18848865086477222434332925362052474200870368468 : Int) * 7) * (31394159105843877497583017143517745614002617027813 : Int) = (4616821927868751628123618640894045264263609297535 : Int) * 7 * 4484879872263411071083288163359677944857516718259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G037082E0LogY ^ 2) * q11EdgeS003G037082E0LogH4)) = N3.frac (4616821927868751628123618640894045264263609297535) (31394159105843877497583017143517745614002617027813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31394159105843877497583017143517745614002617027813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31394159105843877497583017143517745614002617027813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4616821927868751628123618640894045264263609297535 : Int) * 31394159105843877497583017143517745614002617027813 = (4616821927868751628123618640894045264263609297535 : Int) * 31394159105843877497583017143517745614002617027813 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G037082E0LogY ^ 2) * q11EdgeS003G037082E0LogH4)) = q11EdgeS003G037082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082E0LogY ^ 2) 3 2 q11EdgeS003G037082E0LogH4 q11EdgeS003G037082E0LogH3 q11EdgeS003G037082E0LogH4_exact hBridge32
theorem q11EdgeS003G037082E0LogH2_exact : hsum (q11EdgeS003G037082E0LogY ^ 2) 2 4 = q11EdgeS003G037082E0LogH2 := by
  have hBridge1 : q11EdgeS003G037082E0LogY = N3.frac (-88407534661) (461348279227) := rfl
  have hInt2 : (461348279227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (461348279227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (212842234745713959717529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88407534661 : Int) * (-88407534661 : Int) * (212842234745713959717529 : Int) = (7815892184835916384921 : Int) * 461348279227 * 461348279227 := rfl
  have hBridge6 : (q11EdgeS003G037082E0LogY * q11EdgeS003G037082E0LogY) = N3.frac (7815892184835916384921) (212842234745713959717529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082E0LogY ^ 2) = (q11EdgeS003G037082E0LogY * q11EdgeS003G037082E0LogY) := pow_two q11EdgeS003G037082E0LogY
  have hBridge8 : (q11EdgeS003G037082E0LogY ^ 2) = N3.frac (7815892184835916384921) (212842234745713959717529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082E0LogH2 = N3.frac (6862425894174358364248140053998825814358218446774743493890984242398982752) (33410014910251580203144282414886559086743763332950404635414645675083170385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082E0LogH3 = N3.frac (4616821927868751628123618640894045264263609297535) (31394159105843877497583017143517745614002617027813) := rfl
  have hInt19 : (212842234745713959717529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31394159105843877497583017143517745614002617027813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6682002982050316040628856482977311817348752666590080927082929135016634077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7815892184835916384921 : Int) * (4616821927868751628123618640894045264263609297535 : Int) * (6682002982050316040628856482977311817348752666590080927082929135016634077 : Int) = (36084582424808464723856714204302799401893156036932513361611021476469735 : Int) * 212842234745713959717529 * 31394159105843877497583017143517745614002617027813 := rfl
  have hBridge23 : ((q11EdgeS003G037082E0LogY ^ 2) * q11EdgeS003G037082E0LogH3) = N3.frac (36084582424808464723856714204302799401893156036932513361611021476469735) (6682002982050316040628856482977311817348752666590080927082929135016634077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6682002982050316040628856482977311817348752666590080927082929135016634077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33410014910251580203144282414886559086743763332950404635414645675083170385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6682002982050316040628856482977311817348752666590080927082929135016634077 + (36084582424808464723856714204302799401893156036932513361611021476469735 : Int) * 5) * (33410014910251580203144282414886559086743763332950404635414645675083170385 : Int) = (6862425894174358364248140053998825814358218446774743493890984242398982752 : Int) * 5 * 6682002982050316040628856482977311817348752666590080927082929135016634077 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G037082E0LogY ^ 2) * q11EdgeS003G037082E0LogH3)) = N3.frac (6862425894174358364248140053998825814358218446774743493890984242398982752) (33410014910251580203144282414886559086743763332950404635414645675083170385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33410014910251580203144282414886559086743763332950404635414645675083170385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33410014910251580203144282414886559086743763332950404635414645675083170385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6862425894174358364248140053998825814358218446774743493890984242398982752 : Int) * 33410014910251580203144282414886559086743763332950404635414645675083170385 = (6862425894174358364248140053998825814358218446774743493890984242398982752 : Int) * 33410014910251580203144282414886559086743763332950404635414645675083170385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G037082E0LogY ^ 2) * q11EdgeS003G037082E0LogH3)) = q11EdgeS003G037082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082E0LogY ^ 2) 2 3 q11EdgeS003G037082E0LogH3 q11EdgeS003G037082E0LogH2 q11EdgeS003G037082E0LogH3_exact hBridge32
theorem q11EdgeS003G037082E0LogH1_exact : hsum (q11EdgeS003G037082E0LogY ^ 2) 1 5 = q11EdgeS003G037082E0LogH1 := by
  have hBridge1 : q11EdgeS003G037082E0LogY = N3.frac (-88407534661) (461348279227) := rfl
  have hInt2 : (461348279227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (461348279227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (212842234745713959717529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88407534661 : Int) * (-88407534661 : Int) * (212842234745713959717529 : Int) = (7815892184835916384921 : Int) * 461348279227 * 461348279227 := rfl
  have hBridge6 : (q11EdgeS003G037082E0LogY * q11EdgeS003G037082E0LogY) = N3.frac (7815892184835916384921) (212842234745713959717529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082E0LogY ^ 2) = (q11EdgeS003G037082E0LogY * q11EdgeS003G037082E0LogY) := pow_two q11EdgeS003G037082E0LogY
  have hBridge8 : (q11EdgeS003G037082E0LogY ^ 2) = N3.frac (7815892184835916384921) (212842234745713959717529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082E0LogH1 = N3.frac (2423990059710483108055186233889824895459287535634596420945993305941226467476546353558131797942147) (7111062236385570345412793041342023271996592702686703962331255853658718041138974028666656378178665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082E0LogH2 = N3.frac (6862425894174358364248140053998825814358218446774743493890984242398982752) (33410014910251580203144282414886559086743763332950404635414645675083170385) := rfl
  have hInt19 : (212842234745713959717529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33410014910251580203144282414886559086743763332950404635414645675083170385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7111062236385570345412793041342023271996592702686703962331255853658718041138974028666656378178665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7815892184835916384921 : Int) * (6862425894174358364248140053998825814358218446774743493890984242398982752 : Int) * (7111062236385570345412793041342023271996592702686703962331255853658718041138974028666656378178665 : Int) = (53635980915292992917588553442483804793756634739028433502241354721653787096888344002579671882592 : Int) * 212842234745713959717529 * 33410014910251580203144282414886559086743763332950404635414645675083170385 := rfl
  have hBridge23 : ((q11EdgeS003G037082E0LogY ^ 2) * q11EdgeS003G037082E0LogH2) = N3.frac (53635980915292992917588553442483804793756634739028433502241354721653787096888344002579671882592) (7111062236385570345412793041342023271996592702686703962331255853658718041138974028666656378178665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7111062236385570345412793041342023271996592702686703962331255853658718041138974028666656378178665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7111062236385570345412793041342023271996592702686703962331255853658718041138974028666656378178665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7111062236385570345412793041342023271996592702686703962331255853658718041138974028666656378178665 + (53635980915292992917588553442483804793756634739028433502241354721653787096888344002579671882592 : Int) * 3) * (7111062236385570345412793041342023271996592702686703962331255853658718041138974028666656378178665 : Int) = (2423990059710483108055186233889824895459287535634596420945993305941226467476546353558131797942147 : Int) * 3 * 7111062236385570345412793041342023271996592702686703962331255853658718041138974028666656378178665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G037082E0LogY ^ 2) * q11EdgeS003G037082E0LogH2)) = N3.frac (2423990059710483108055186233889824895459287535634596420945993305941226467476546353558131797942147) (7111062236385570345412793041342023271996592702686703962331255853658718041138974028666656378178665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7111062236385570345412793041342023271996592702686703962331255853658718041138974028666656378178665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7111062236385570345412793041342023271996592702686703962331255853658718041138974028666656378178665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2423990059710483108055186233889824895459287535634596420945993305941226467476546353558131797942147 : Int) * 7111062236385570345412793041342023271996592702686703962331255853658718041138974028666656378178665 = (2423990059710483108055186233889824895459287535634596420945993305941226467476546353558131797942147 : Int) * 7111062236385570345412793041342023271996592702686703962331255853658718041138974028666656378178665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G037082E0LogY ^ 2) * q11EdgeS003G037082E0LogH2)) = q11EdgeS003G037082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082E0LogY ^ 2) 1 4 q11EdgeS003G037082E0LogH2 q11EdgeS003G037082E0LogH1 q11EdgeS003G037082E0LogH2_exact hBridge32
theorem q11EdgeS003G037082E0LogH0_exact : hsum (q11EdgeS003G037082E0LogY ^ 2) 0 6 = q11EdgeS003G037082E0LogH0 := by
  have hBridge1 : q11EdgeS003G037082E0LogY = N3.frac (-88407534661) (461348279227) := rfl
  have hInt2 : (461348279227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (461348279227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (212842234745713959717529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88407534661 : Int) * (-88407534661 : Int) * (212842234745713959717529 : Int) = (7815892184835916384921 : Int) * 461348279227 * 461348279227 := rfl
  have hBridge6 : (q11EdgeS003G037082E0LogY * q11EdgeS003G037082E0LogY) = N3.frac (7815892184835916384921) (212842234745713959717529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082E0LogY ^ 2) = (q11EdgeS003G037082E0LogY * q11EdgeS003G037082E0LogY) := pow_two q11EdgeS003G037082E0LogY
  have hBridge8 : (q11EdgeS003G037082E0LogY ^ 2) = N3.frac (7815892184835916384921) (212842234745713959717529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082E0LogH0 = N3.frac (1532480022771970367009591594758859689581398706362142566633879567467252633511279807899825335015893116896418076410235484172) (1513534377808159255774681411261163883772251256619749468602691457695414300913474083471746674297494624616980770862894318785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082E0LogH1 = N3.frac (2423990059710483108055186233889824895459287535634596420945993305941226467476546353558131797942147) (7111062236385570345412793041342023271996592702686703962331255853658718041138974028666656378178665) := rfl
  have hInt19 : (212842234745713959717529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7111062236385570345412793041342023271996592702686703962331255853658718041138974028666656378178665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1513534377808159255774681411261163883772251256619749468602691457695414300913474083471746674297494624616980770862894318785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7815892184835916384921 : Int) * (2423990059710483108055186233889824895459287535634596420945993305941226467476546353558131797942147 : Int) * (1513534377808159255774681411261163883772251256619749468602691457695414300913474083471746674297494624616980770862894318785 : Int) = (18945644963811111234910183497695805809147449742393098031188109771838332597805724428078660718398492279437305547341165387 : Int) * 212842234745713959717529 * 7111062236385570345412793041342023271996592702686703962331255853658718041138974028666656378178665 := rfl
  have hBridge23 : ((q11EdgeS003G037082E0LogY ^ 2) * q11EdgeS003G037082E0LogH1) = N3.frac (18945644963811111234910183497695805809147449742393098031188109771838332597805724428078660718398492279437305547341165387) (1513534377808159255774681411261163883772251256619749468602691457695414300913474083471746674297494624616980770862894318785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1513534377808159255774681411261163883772251256619749468602691457695414300913474083471746674297494624616980770862894318785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1513534377808159255774681411261163883772251256619749468602691457695414300913474083471746674297494624616980770862894318785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1513534377808159255774681411261163883772251256619749468602691457695414300913474083471746674297494624616980770862894318785 + (18945644963811111234910183497695805809147449742393098031188109771838332597805724428078660718398492279437305547341165387 : Int) * 1) * (1513534377808159255774681411261163883772251256619749468602691457695414300913474083471746674297494624616980770862894318785 : Int) = (1532480022771970367009591594758859689581398706362142566633879567467252633511279807899825335015893116896418076410235484172 : Int) * 1 * 1513534377808159255774681411261163883772251256619749468602691457695414300913474083471746674297494624616980770862894318785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G037082E0LogY ^ 2) * q11EdgeS003G037082E0LogH1)) = N3.frac (1532480022771970367009591594758859689581398706362142566633879567467252633511279807899825335015893116896418076410235484172) (1513534377808159255774681411261163883772251256619749468602691457695414300913474083471746674297494624616980770862894318785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1513534377808159255774681411261163883772251256619749468602691457695414300913474083471746674297494624616980770862894318785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1513534377808159255774681411261163883772251256619749468602691457695414300913474083471746674297494624616980770862894318785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1532480022771970367009591594758859689581398706362142566633879567467252633511279807899825335015893116896418076410235484172 : Int) * 1513534377808159255774681411261163883772251256619749468602691457695414300913474083471746674297494624616980770862894318785 = (1532480022771970367009591594758859689581398706362142566633879567467252633511279807899825335015893116896418076410235484172 : Int) * 1513534377808159255774681411261163883772251256619749468602691457695414300913474083471746674297494624616980770862894318785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G037082E0LogY ^ 2) * q11EdgeS003G037082E0LogH1)) = q11EdgeS003G037082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082E0LogY ^ 2) 0 5 q11EdgeS003G037082E0LogH1 q11EdgeS003G037082E0LogH0 q11EdgeS003G037082E0LogH1_exact hBridge32
theorem q11EdgeS003G037082E0LogP0_exact : (q11EdgeS003G037082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G037082E0LogP0 := by
  have hBridge1 : q11EdgeS003G037082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G037082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G037082E0LogP1_exact : (q11EdgeS003G037082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G037082E0LogP1 := by
  have hBridge1 : q11EdgeS003G037082E0LogP1 = N3.frac (7815892184835916384921) (212842234745713959717529) := rfl
  have hBridge2 : q11EdgeS003G037082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G037082E0LogY = N3.frac (-88407534661) (461348279227) := rfl
  have hInt4 : (461348279227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461348279227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (212842234745713959717529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88407534661 : Int) * (-88407534661 : Int) * (212842234745713959717529 : Int) = (7815892184835916384921 : Int) * 461348279227 * 461348279227 := rfl
  have hBridge8 : (q11EdgeS003G037082E0LogY * q11EdgeS003G037082E0LogY) = N3.frac (7815892184835916384921) (212842234745713959717529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082E0LogY ^ 2) = (q11EdgeS003G037082E0LogY * q11EdgeS003G037082E0LogY) := pow_two q11EdgeS003G037082E0LogY
  have hBridge10 : (q11EdgeS003G037082E0LogY ^ 2) = N3.frac (7815892184835916384921) (212842234745713959717529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (212842234745713959717529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (212842234745713959717529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7815892184835916384921 : Int) * (212842234745713959717529 : Int) = (7815892184835916384921 : Int) * 1 * 212842234745713959717529 := rfl
  have hBridge15 : (q11EdgeS003G037082E0LogP0 * (q11EdgeS003G037082E0LogY ^ 2)) = N3.frac (7815892184835916384921) (212842234745713959717529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (212842234745713959717529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (212842234745713959717529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7815892184835916384921 : Int) * 212842234745713959717529 = (7815892184835916384921 : Int) * 212842234745713959717529 := rfl
  have hBridge19 : (q11EdgeS003G037082E0LogP0 * (q11EdgeS003G037082E0LogY ^ 2)) = q11EdgeS003G037082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082E0LogY ^ 2) 0 q11EdgeS003G037082E0LogP0 q11EdgeS003G037082E0LogP1 q11EdgeS003G037082E0LogP0_exact hBridge19
theorem q11EdgeS003G037082E0LogP2_exact : (q11EdgeS003G037082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G037082E0LogP2 := by
  have hBridge1 : q11EdgeS003G037082E0LogP2 = N3.frac (61088170644979154535461914917507393436176241) (45301816891549606778619072357168464089469865841) := rfl
  have hBridge2 : q11EdgeS003G037082E0LogP1 = N3.frac (7815892184835916384921) (212842234745713959717529) := rfl
  have hBridge3 : q11EdgeS003G037082E0LogY = N3.frac (-88407534661) (461348279227) := rfl
  have hInt4 : (461348279227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461348279227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (212842234745713959717529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88407534661 : Int) * (-88407534661 : Int) * (212842234745713959717529 : Int) = (7815892184835916384921 : Int) * 461348279227 * 461348279227 := rfl
  have hBridge8 : (q11EdgeS003G037082E0LogY * q11EdgeS003G037082E0LogY) = N3.frac (7815892184835916384921) (212842234745713959717529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082E0LogY ^ 2) = (q11EdgeS003G037082E0LogY * q11EdgeS003G037082E0LogY) := pow_two q11EdgeS003G037082E0LogY
  have hBridge10 : (q11EdgeS003G037082E0LogY ^ 2) = N3.frac (7815892184835916384921) (212842234745713959717529) := hBridge9.trans hBridge8
  have hInt11 : (212842234745713959717529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (212842234745713959717529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45301816891549606778619072357168464089469865841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7815892184835916384921 : Int) * (7815892184835916384921 : Int) * (45301816891549606778619072357168464089469865841 : Int) = (61088170644979154535461914917507393436176241 : Int) * 212842234745713959717529 * 212842234745713959717529 := rfl
  have hBridge15 : (q11EdgeS003G037082E0LogP1 * (q11EdgeS003G037082E0LogY ^ 2)) = N3.frac (61088170644979154535461914917507393436176241) (45301816891549606778619072357168464089469865841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45301816891549606778619072357168464089469865841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45301816891549606778619072357168464089469865841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61088170644979154535461914917507393436176241 : Int) * 45301816891549606778619072357168464089469865841 = (61088170644979154535461914917507393436176241 : Int) * 45301816891549606778619072357168464089469865841 := rfl
  have hBridge19 : (q11EdgeS003G037082E0LogP1 * (q11EdgeS003G037082E0LogY ^ 2)) = q11EdgeS003G037082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082E0LogY ^ 2) 1 q11EdgeS003G037082E0LogP1 q11EdgeS003G037082E0LogP2 q11EdgeS003G037082E0LogP1_exact hBridge19
theorem q11EdgeS003G037082E0LogP3_exact : (q11EdgeS003G037082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G037082E0LogP3 := by
  have hBridge1 : q11EdgeS003G037082E0LogP3 = N3.frac (477458555530015415543633059412105366134741647131858431518150861961) (9642139945238551285178725083661344613778863876753363531144197886026889) := rfl
  have hBridge2 : q11EdgeS003G037082E0LogP2 = N3.frac (61088170644979154535461914917507393436176241) (45301816891549606778619072357168464089469865841) := rfl
  have hBridge3 : q11EdgeS003G037082E0LogY = N3.frac (-88407534661) (461348279227) := rfl
  have hInt4 : (461348279227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461348279227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (212842234745713959717529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88407534661 : Int) * (-88407534661 : Int) * (212842234745713959717529 : Int) = (7815892184835916384921 : Int) * 461348279227 * 461348279227 := rfl
  have hBridge8 : (q11EdgeS003G037082E0LogY * q11EdgeS003G037082E0LogY) = N3.frac (7815892184835916384921) (212842234745713959717529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082E0LogY ^ 2) = (q11EdgeS003G037082E0LogY * q11EdgeS003G037082E0LogY) := pow_two q11EdgeS003G037082E0LogY
  have hBridge10 : (q11EdgeS003G037082E0LogY ^ 2) = N3.frac (7815892184835916384921) (212842234745713959717529) := hBridge9.trans hBridge8
  have hInt11 : (45301816891549606778619072357168464089469865841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (212842234745713959717529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9642139945238551285178725083661344613778863876753363531144197886026889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61088170644979154535461914917507393436176241 : Int) * (7815892184835916384921 : Int) * (9642139945238551285178725083661344613778863876753363531144197886026889 : Int) = (477458555530015415543633059412105366134741647131858431518150861961 : Int) * 45301816891549606778619072357168464089469865841 * 212842234745713959717529 := rfl
  have hBridge15 : (q11EdgeS003G037082E0LogP2 * (q11EdgeS003G037082E0LogY ^ 2)) = N3.frac (477458555530015415543633059412105366134741647131858431518150861961) (9642139945238551285178725083661344613778863876753363531144197886026889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9642139945238551285178725083661344613778863876753363531144197886026889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9642139945238551285178725083661344613778863876753363531144197886026889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (477458555530015415543633059412105366134741647131858431518150861961 : Int) * 9642139945238551285178725083661344613778863876753363531144197886026889 = (477458555530015415543633059412105366134741647131858431518150861961 : Int) * 9642139945238551285178725083661344613778863876753363531144197886026889 := rfl
  have hBridge19 : (q11EdgeS003G037082E0LogP2 * (q11EdgeS003G037082E0LogY ^ 2)) = q11EdgeS003G037082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082E0LogY ^ 2) 2 q11EdgeS003G037082E0LogP2 q11EdgeS003G037082E0LogP3 q11EdgeS003G037082E0LogP2_exact hBridge19
theorem q11EdgeS003G037082E0LogP4_exact : (q11EdgeS003G037082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G037082E0LogP4 := by
  have hBridge1 : q11EdgeS003G037082E0LogP4 = N3.frac (3731764592750092893435246759291717305119295861882076668951978704416848727149139212890081) (2052254613675489277175409247140555056853273507268890032418832858198764225436933341606538637281) := rfl
  have hBridge2 : q11EdgeS003G037082E0LogP3 = N3.frac (477458555530015415543633059412105366134741647131858431518150861961) (9642139945238551285178725083661344613778863876753363531144197886026889) := rfl
  have hBridge3 : q11EdgeS003G037082E0LogY = N3.frac (-88407534661) (461348279227) := rfl
  have hInt4 : (461348279227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461348279227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (212842234745713959717529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88407534661 : Int) * (-88407534661 : Int) * (212842234745713959717529 : Int) = (7815892184835916384921 : Int) * 461348279227 * 461348279227 := rfl
  have hBridge8 : (q11EdgeS003G037082E0LogY * q11EdgeS003G037082E0LogY) = N3.frac (7815892184835916384921) (212842234745713959717529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082E0LogY ^ 2) = (q11EdgeS003G037082E0LogY * q11EdgeS003G037082E0LogY) := pow_two q11EdgeS003G037082E0LogY
  have hBridge10 : (q11EdgeS003G037082E0LogY ^ 2) = N3.frac (7815892184835916384921) (212842234745713959717529) := hBridge9.trans hBridge8
  have hInt11 : (9642139945238551285178725083661344613778863876753363531144197886026889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (212842234745713959717529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2052254613675489277175409247140555056853273507268890032418832858198764225436933341606538637281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (477458555530015415543633059412105366134741647131858431518150861961 : Int) * (7815892184835916384921 : Int) * (2052254613675489277175409247140555056853273507268890032418832858198764225436933341606538637281 : Int) = (3731764592750092893435246759291717305119295861882076668951978704416848727149139212890081 : Int) * 9642139945238551285178725083661344613778863876753363531144197886026889 * 212842234745713959717529 := rfl
  have hBridge15 : (q11EdgeS003G037082E0LogP3 * (q11EdgeS003G037082E0LogY ^ 2)) = N3.frac (3731764592750092893435246759291717305119295861882076668951978704416848727149139212890081) (2052254613675489277175409247140555056853273507268890032418832858198764225436933341606538637281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2052254613675489277175409247140555056853273507268890032418832858198764225436933341606538637281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2052254613675489277175409247140555056853273507268890032418832858198764225436933341606538637281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3731764592750092893435246759291717305119295861882076668951978704416848727149139212890081 : Int) * 2052254613675489277175409247140555056853273507268890032418832858198764225436933341606538637281 = (3731764592750092893435246759291717305119295861882076668951978704416848727149139212890081 : Int) * 2052254613675489277175409247140555056853273507268890032418832858198764225436933341606538637281 := rfl
  have hBridge19 : (q11EdgeS003G037082E0LogP3 * (q11EdgeS003G037082E0LogY ^ 2)) = q11EdgeS003G037082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082E0LogY ^ 2) 3 q11EdgeS003G037082E0LogP3 q11EdgeS003G037082E0LogP4 q11EdgeS003G037082E0LogP3_exact hBridge19
theorem q11EdgeS003G037082E0LogP5_exact : (q11EdgeS003G037082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G037082E0LogP5 := by
  have hBridge1 : q11EdgeS003G037082E0LogP5 = N3.frac (29167069716122837278822335513126787025048160710620884690056026279500589964781215179796924896282943914058868601) (436806458241893003109576164866136762993434706095165791804528559219455786699415319905265995468252416916877567348598649) := rfl
  have hBridge2 : q11EdgeS003G037082E0LogP4 = N3.frac (3731764592750092893435246759291717305119295861882076668951978704416848727149139212890081) (2052254613675489277175409247140555056853273507268890032418832858198764225436933341606538637281) := rfl
  have hBridge3 : q11EdgeS003G037082E0LogY = N3.frac (-88407534661) (461348279227) := rfl
  have hInt4 : (461348279227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461348279227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (212842234745713959717529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88407534661 : Int) * (-88407534661 : Int) * (212842234745713959717529 : Int) = (7815892184835916384921 : Int) * 461348279227 * 461348279227 := rfl
  have hBridge8 : (q11EdgeS003G037082E0LogY * q11EdgeS003G037082E0LogY) = N3.frac (7815892184835916384921) (212842234745713959717529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082E0LogY ^ 2) = (q11EdgeS003G037082E0LogY * q11EdgeS003G037082E0LogY) := pow_two q11EdgeS003G037082E0LogY
  have hBridge10 : (q11EdgeS003G037082E0LogY ^ 2) = N3.frac (7815892184835916384921) (212842234745713959717529) := hBridge9.trans hBridge8
  have hInt11 : (2052254613675489277175409247140555056853273507268890032418832858198764225436933341606538637281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (212842234745713959717529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (436806458241893003109576164866136762993434706095165791804528559219455786699415319905265995468252416916877567348598649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3731764592750092893435246759291717305119295861882076668951978704416848727149139212890081 : Int) * (7815892184835916384921 : Int) * (436806458241893003109576164866136762993434706095165791804528559219455786699415319905265995468252416916877567348598649 : Int) = (29167069716122837278822335513126787025048160710620884690056026279500589964781215179796924896282943914058868601 : Int) * 2052254613675489277175409247140555056853273507268890032418832858198764225436933341606538637281 * 212842234745713959717529 := rfl
  have hBridge15 : (q11EdgeS003G037082E0LogP4 * (q11EdgeS003G037082E0LogY ^ 2)) = N3.frac (29167069716122837278822335513126787025048160710620884690056026279500589964781215179796924896282943914058868601) (436806458241893003109576164866136762993434706095165791804528559219455786699415319905265995468252416916877567348598649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (436806458241893003109576164866136762993434706095165791804528559219455786699415319905265995468252416916877567348598649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (436806458241893003109576164866136762993434706095165791804528559219455786699415319905265995468252416916877567348598649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29167069716122837278822335513126787025048160710620884690056026279500589964781215179796924896282943914058868601 : Int) * 436806458241893003109576164866136762993434706095165791804528559219455786699415319905265995468252416916877567348598649 = (29167069716122837278822335513126787025048160710620884690056026279500589964781215179796924896282943914058868601 : Int) * 436806458241893003109576164866136762993434706095165791804528559219455786699415319905265995468252416916877567348598649 := rfl
  have hBridge19 : (q11EdgeS003G037082E0LogP4 * (q11EdgeS003G037082E0LogY ^ 2)) = q11EdgeS003G037082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082E0LogY ^ 2) 4 q11EdgeS003G037082E0LogP4 q11EdgeS003G037082E0LogP5 q11EdgeS003G037082E0LogP4_exact hBridge19
theorem q11EdgeS003G037082E0LogP6_exact : (q11EdgeS003G037082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G037082E0LogP6 := by
  have hBridge1 : q11EdgeS003G037082E0LogP6 = N3.frac (227966672248808814147291500708155983724469630872823805213316594659521689573633041686443584105878126484616460161430402132927276765521) (92970862723564892776562649902349456927625796745941634832198474458753227357148940275718915206148905997499786831704226346304741669914031018321) := rfl
  have hBridge2 : q11EdgeS003G037082E0LogP5 = N3.frac (29167069716122837278822335513126787025048160710620884690056026279500589964781215179796924896282943914058868601) (436806458241893003109576164866136762993434706095165791804528559219455786699415319905265995468252416916877567348598649) := rfl
  have hBridge3 : q11EdgeS003G037082E0LogY = N3.frac (-88407534661) (461348279227) := rfl
  have hInt4 : (461348279227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461348279227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (212842234745713959717529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88407534661 : Int) * (-88407534661 : Int) * (212842234745713959717529 : Int) = (7815892184835916384921 : Int) * 461348279227 * 461348279227 := rfl
  have hBridge8 : (q11EdgeS003G037082E0LogY * q11EdgeS003G037082E0LogY) = N3.frac (7815892184835916384921) (212842234745713959717529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082E0LogY ^ 2) = (q11EdgeS003G037082E0LogY * q11EdgeS003G037082E0LogY) := pow_two q11EdgeS003G037082E0LogY
  have hBridge10 : (q11EdgeS003G037082E0LogY ^ 2) = N3.frac (7815892184835916384921) (212842234745713959717529) := hBridge9.trans hBridge8
  have hInt11 : (436806458241893003109576164866136762993434706095165791804528559219455786699415319905265995468252416916877567348598649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (212842234745713959717529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (92970862723564892776562649902349456927625796745941634832198474458753227357148940275718915206148905997499786831704226346304741669914031018321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29167069716122837278822335513126787025048160710620884690056026279500589964781215179796924896282943914058868601 : Int) * (7815892184835916384921 : Int) * (92970862723564892776562649902349456927625796745941634832198474458753227357148940275718915206148905997499786831704226346304741669914031018321 : Int) = (227966672248808814147291500708155983724469630872823805213316594659521689573633041686443584105878126484616460161430402132927276765521 : Int) * 436806458241893003109576164866136762993434706095165791804528559219455786699415319905265995468252416916877567348598649 * 212842234745713959717529 := rfl
  have hBridge15 : (q11EdgeS003G037082E0LogP5 * (q11EdgeS003G037082E0LogY ^ 2)) = N3.frac (227966672248808814147291500708155983724469630872823805213316594659521689573633041686443584105878126484616460161430402132927276765521) (92970862723564892776562649902349456927625796745941634832198474458753227357148940275718915206148905997499786831704226346304741669914031018321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (92970862723564892776562649902349456927625796745941634832198474458753227357148940275718915206148905997499786831704226346304741669914031018321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (92970862723564892776562649902349456927625796745941634832198474458753227357148940275718915206148905997499786831704226346304741669914031018321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (227966672248808814147291500708155983724469630872823805213316594659521689573633041686443584105878126484616460161430402132927276765521 : Int) * 92970862723564892776562649902349456927625796745941634832198474458753227357148940275718915206148905997499786831704226346304741669914031018321 = (227966672248808814147291500708155983724469630872823805213316594659521689573633041686443584105878126484616460161430402132927276765521 : Int) * 92970862723564892776562649902349456927625796745941634832198474458753227357148940275718915206148905997499786831704226346304741669914031018321 := rfl
  have hBridge19 : (q11EdgeS003G037082E0LogP5 * (q11EdgeS003G037082E0LogY ^ 2)) = q11EdgeS003G037082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082E0LogY ^ 2) 5 q11EdgeS003G037082E0LogP5 q11EdgeS003G037082E0LogP6 q11EdgeS003G037082E0LogP5_exact hBridge19
def q11EdgeS003G037082E0LogPositive : QI := ⟨((1859699542901 : Rat) / 1099511627776), ((232462443131 : Rat) / 137438953472)⟩
theorem q11EdgeS003G037082E0LogPositive_exact : logPos q11EdgeS003G037082E0LogArgument q11EdgeS003G037082E0LogK = q11EdgeS003G037082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G037082E0LogArgument q11EdgeS003G037082E0LogK q11EdgeS003G037082E0LogDown q11EdgeS003G037082E0LogUp q11EdgeS003G037082E0LogY q11EdgeS003G037082E0LogH0 q11EdgeS003G037082E0LogP6 q11EdgeS003G037082E0LogPositive
    q11EdgeS003G037082E0LogDown_exact q11EdgeS003G037082E0LogUp_exact q11EdgeS003G037082E0LogY_exact q11EdgeS003G037082E0LogH0_exact q11EdgeS003G037082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082E0LogDown = N3.frac (186470372283) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G037082E0LogUp = N3.frac (745881489133) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G037082E0LogY = N3.frac (-88407534661) (461348279227) := rfl
  have hBridge7 : q11EdgeS003G037082E0LogH0 = N3.frac (1532480022771970367009591594758859689581398706362142566633879567467252633511279807899825335015893116896418076410235484172) (1513534377808159255774681411261163883772251256619749468602691457695414300913474083471746674297494624616980770862894318785) := rfl
  have hBridge8 : q11EdgeS003G037082E0LogP6 = N3.frac (227966672248808814147291500708155983724469630872823805213316594659521689573633041686443584105878126484616460161430402132927276765521) (92970862723564892776562649902349456927625796745941634832198474458753227357148940275718915206148905997499786831704226346304741669914031018321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (186470372283 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186470372282 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G037082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (461348279227 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461348279226 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-88407534661 : Int) * 1 < (0 : Int) * 461348279227 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88407534660 rfl
  have hBridge16 : q11EdgeS003G037082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G037082E0LogY) = N3.frac (88407534661) (461348279227) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-88407534661) (461348279227))
  have hInt18 : (461348279227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1513534377808159255774681411261163883772251256619749468602691457695414300913474083471746674297494624616980770862894318785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (698266480752702368572022231919481857671568346813409810003699368148591654815278442628151290259209174144326392601744273916214131379195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-88407534661 : Int) * (1532480022771970367009591594758859689581398706362142566633879567467252633511279807899825335015893116896418076410235484172 : Int) * (698266480752702368572022231919481857671568346813409810003699368148591654815278442628151290259209174144326392601744273916214131379195 : Int) = (-135482780730503039520665359833098153943503206713571680177908209957760825179591999751373229921263507717891405836984840022108206885692 : Int) * 461348279227 * 1513534377808159255774681411261163883772251256619749468602691457695414300913474083471746674297494624616980770862894318785 := rfl
  have hBridge22 : (q11EdgeS003G037082E0LogY * q11EdgeS003G037082E0LogH0) = N3.frac (-135482780730503039520665359833098153943503206713571680177908209957760825179591999751373229921263507717891405836984840022108206885692) (698266480752702368572022231919481857671568346813409810003699368148591654815278442628151290259209174144326392601744273916214131379195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (698266480752702368572022231919481857671568346813409810003699368148591654815278442628151290259209174144326392601744273916214131379195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (698266480752702368572022231919481857671568346813409810003699368148591654815278442628151290259209174144326392601744273916214131379195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-135482780730503039520665359833098153943503206713571680177908209957760825179591999751373229921263507717891405836984840022108206885692 : Int) * (698266480752702368572022231919481857671568346813409810003699368148591654815278442628151290259209174144326392601744273916214131379195 : Int) = (-270965561461006079041330719666196307887006413427143360355816419915521650359183999502746459842527015435782811673969680044216413771384 : Int) * 1 * 698266480752702368572022231919481857671568346813409810003699368148591654815278442628151290259209174144326392601744273916214131379195 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G037082E0LogY * q11EdgeS003G037082E0LogH0)) = N3.frac (-270965561461006079041330719666196307887006413427143360355816419915521650359183999502746459842527015435782811673969680044216413771384) (698266480752702368572022231919481857671568346813409810003699368148591654815278442628151290259209174144326392601744273916214131379195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (461348279227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (92970862723564892776562649902349456927625796745941634832198474458753227357148940275718915206148905997499786831704226346304741669914031018321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42891947535766301865535940728408161537978115607315029325609971084880311629053364552949516460691921751475106619106059072691009959565600647325495860717867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (88407534661 : Int) * (227966672248808814147291500708155983724469630872823805213316594659521689573633041686443584105878126484616460161430402132927276765521 : Int) * (42891947535766301865535940728408161537978115607315029325609971084880311629053364552949516460691921751475106619106059072691009959565600647325495860717867 : Int) = (20153971478389392052688980508127006176515600765231046242342199341128151264662245444589119055661489161030471785012783931905936550040137777223381 : Int) * 461348279227 * 92970862723564892776562649902349456927625796745941634832198474458753227357148940275718915206148905997499786831704226346304741669914031018321 := rfl
  have hBridge32 : ((-q11EdgeS003G037082E0LogY) * q11EdgeS003G037082E0LogP6) = N3.frac (20153971478389392052688980508127006176515600765231046242342199341128151264662245444589119055661489161030471785012783931905936550040137777223381) (42891947535766301865535940728408161537978115607315029325609971084880311629053364552949516460691921751475106619106059072691009959565600647325495860717867) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (461348279227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (461348279227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (212842234745713959717529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-88407534661 : Int) * (-88407534661 : Int) * (212842234745713959717529 : Int) = (7815892184835916384921 : Int) * 461348279227 * 461348279227 := rfl
  have hBridge37 : (q11EdgeS003G037082E0LogY * q11EdgeS003G037082E0LogY) = N3.frac (7815892184835916384921) (212842234745713959717529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G037082E0LogY ^ 2) = (q11EdgeS003G037082E0LogY * q11EdgeS003G037082E0LogY) := pow_two q11EdgeS003G037082E0LogY
  have hBridge39 : (q11EdgeS003G037082E0LogY ^ 2) = N3.frac (7815892184835916384921) (212842234745713959717529) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (212842234745713959717529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (212842234745713959717529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 212842234745713959717529 - (7815892184835916384921 : Int) * 1) * (212842234745713959717529 : Int) = (205026342560878043332608 : Int) * 1 * 212842234745713959717529 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G037082E0LogY ^ 2)) = N3.frac (205026342560878043332608) (212842234745713959717529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (42891947535766301865535940728408161537978115607315029325609971084880311629053364552949516460691921751475106619106059072691009959565600647325495860717867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (212842234745713959717529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (41316889662794317660138346559729398906568711102236531806594249064360286837440774835093332695697342978882126695943008060605921320763882594609504278544384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (205026342560878043332608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (20153971478389392052688980508127006176515600765231046242342199341128151264662245444589119055661489161030471785012783931905936550040137777223381 : Int) * 212842234745713959717529 * (41316889662794317660138346559729398906568711102236531806594249064360286837440774835093332695697342978882126695943008060605921320763882594609504278544384 : Int) = (20153971478389392052688980508127006176515600765231046242342199341128151264662245444589119055661489161030471785012783931905936550040137777223381 : Int) * 42891947535766301865535940728408161537978115607315029325609971084880311629053364552949516460691921751475106619106059072691009959565600647325495860717867 * (205026342560878043332608 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G037082E0LogY) * q11EdgeS003G037082E0LogP6) / ((1 : Rat) - (q11EdgeS003G037082E0LogY ^ 2))) = N3.frac (20153971478389392052688980508127006176515600765231046242342199341128151264662245444589119055661489161030471785012783931905936550040137777223381) (41316889662794317660138346559729398906568711102236531806594249064360286837440774835093332695697342978882126695943008060605921320763882594609504278544384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (41316889662794317660138346559729398906568711102236531806594249064360286837440774835093332695697342978882126695943008060605921320763882594609504278544384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (20658444831397158830069173279864699453284355551118265903297124532180143418720387417546666347848671489441063347971504030302960660381941297304752139272192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (20153971478389392052688980508127006176515600765231046242342199341128151264662245444589119055661489161030471785012783931905936550040137777223381 : Int) * (20658444831397158830069173279864699453284355551118265903297124532180143418720387417546666347848671489441063347971504030302960660381941297304752139272192 : Int) = (20153971478389392052688980508127006176515600765231046242342199341128151264662245444589119055661489161030471785012783931905936550040137777223381 : Int) * 1 * 41316889662794317660138346559729398906568711102236531806594249064360286837440774835093332695697342978882126695943008060605921320763882594609504278544384 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G037082E0LogY) * q11EdgeS003G037082E0LogP6) / ((1 : Rat) - (q11EdgeS003G037082E0LogY ^ 2)))) = N3.frac (20153971478389392052688980508127006176515600765231046242342199341128151264662245444589119055661489161030471785012783931905936550040137777223381) (20658444831397158830069173279864699453284355551118265903297124532180143418720387417546666347848671489441063347971504030302960660381941297304752139272192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G037082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G037082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G037082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G037082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((745881489133 : Int) * 274877906944 - (186470372283 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G037082E0LogUp - q11EdgeS003G037082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (745881489132 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (186470372283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (745881489132 : Int) = (1 : Int) * 1099511627776 * (186470372283 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G037082E0LogUp - q11EdgeS003G037082E0LogDown) / q11EdgeS003G037082E0LogDown) = N3.frac (1) (745881489132) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (698266480752702368572022231919481857671568346813409810003699368148591654815278442628151290259209174144326392601744273916214131379195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (20658444831397158830069173279864699453284355551118265903297124532180143418720387417546666347848671489441063347971504030302960660381941297304752139272192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (23860503780263718448729895138243727868543430661541597118308178834668065648622047467266399631765215570304428166907087154999919562741142198386988720859381760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-270965561461006079041330719666196307887006413427143360355816419915521650359183999502746459842527015435782811673969680044216413771384 : Int) * 20658444831397158830069173279864699453284355551118265903297124532180143418720387417546666347848671489441063347971504030302960660381941297304752139272192 - (20153971478389392052688980508127006176515600765231046242342199341128151264662245444589119055661489161030471785012783931905936550040137777223381 : Int) * 698266480752702368572022231919481857671568346813409810003699368148591654815278442628151290259209174144326392601744273916214131379195) * (23860503780263718448729895138243727868543430661541597118308178834668065648622047467266399631765215570304428166907087154999919562741142198386988720859381760 : Int) = (-9259179694328651382269335846791587513539258917830640641923088275372698416612661026656413391107780715829056796247658453885533304967564842304165844890419967 : Int) * 698266480752702368572022231919481857671568346813409810003699368148591654815278442628151290259209174144326392601744273916214131379195 * 20658444831397158830069173279864699453284355551118265903297124532180143418720387417546666347848671489441063347971504030302960660381941297304752139272192 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G037082E0LogY * q11EdgeS003G037082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082E0LogY) * q11EdgeS003G037082E0LogP6) / ((1 : Rat) - (q11EdgeS003G037082E0LogY ^ 2))))) = N3.frac (-9259179694328651382269335846791587513539258917830640641923088275372698416612661026656413391107780715829056796247658453885533304967564842304165844890419967) (23860503780263718448729895138243727868543430661541597118308178834668065648622047467266399631765215570304428166907087154999919562741142198386988720859381760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G037082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (23860503780263718448729895138243727868543430661541597118308178834668065648622047467266399631765215570304428166907087154999919562741142198386988720859381760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2275514963175174565194119943451283251623480859903487884360139735667044224607662913061752284218331868200724426928242412090293842577089519346903678976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-9259179694328651382269335846791587513539258917830640641923088275372698416612661026656413391107780715829056796247658453885533304967564842304165844890419967 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 23860503780263718448729895138243727868543430661541597118308178834668065648622047467266399631765215570304428166907087154999919562741142198386988720859381760) * (2275514963175174565194119943451283251623480859903487884360139735667044224607662913061752284218331868200724426928242412090293842577089519346903678976000000000000000000000 : Int) = (3848776156593369334329582820645862580517878977567856635329248153406825605773831344122767615858568957428532320327801641181357883562550650270105374873298354748515804791601 : Int) * 23860503780263718448729895138243727868543430661541597118308178834668065648622047467266399631765215570304428166907087154999919562741142198386988720859381760 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G037082E0LogY * q11EdgeS003G037082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082E0LogY) * q11EdgeS003G037082E0LogP6) / ((1 : Rat) - (q11EdgeS003G037082E0LogY ^ 2))))) + ((q11EdgeS003G037082E0LogK : Rat) * L2.lo)) = N3.frac (3848776156593369334329582820645862580517878977567856635329248153406825605773831344122767615858568957428532320327801641181357883562550650270105374873298354748515804791601) (2275514963175174565194119943451283251623480859903487884360139735667044224607662913061752284218331868200724426928242412090293842577089519346903678976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (698266480752702368572022231919481857671568346813409810003699368148591654815278442628151290259209174144326392601744273916214131379195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (20658444831397158830069173279864699453284355551118265903297124532180143418720387417546666347848671489441063347971504030302960660381941297304752139272192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (23860503780263718448729895138243727868543430661541597118308178834668065648622047467266399631765215570304428166907087154999919562741142198386988720859381760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-270965561461006079041330719666196307887006413427143360355816419915521650359183999502746459842527015435782811673969680044216413771384 : Int) * 20658444831397158830069173279864699453284355551118265903297124532180143418720387417546666347848671489441063347971504030302960660381941297304752139272192 + (20153971478389392052688980508127006176515600765231046242342199341128151264662245444589119055661489161030471785012783931905936550040137777223381 : Int) * 698266480752702368572022231919481857671568346813409810003699368148591654815278442628151290259209174144326392601744273916214131379195) * (23860503780263718448729895138243727868543430661541597118308178834668065648622047467266399631765215570304428166907087154999919562741142198386988720859381760 : Int) = (-9259179647772977267189840205080042539765874650079602874239371455562217938606631605286626414106915697251016834267268630506002422264851411711447579504409857 : Int) * 698266480752702368572022231919481857671568346813409810003699368148591654815278442628151290259209174144326392601744273916214131379195 * 20658444831397158830069173279864699453284355551118265903297124532180143418720387417546666347848671489441063347971504030302960660381941297304752139272192 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G037082E0LogY * q11EdgeS003G037082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082E0LogY) * q11EdgeS003G037082E0LogP6) / ((1 : Rat) - (q11EdgeS003G037082E0LogY ^ 2))))) = N3.frac (-9259179647772977267189840205080042539765874650079602874239371455562217938606631605286626414106915697251016834267268630506002422264851411711447579504409857) (23860503780263718448729895138243727868543430661541597118308178834668065648622047467266399631765215570304428166907087154999919562741142198386988720859381760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (23860503780263718448729895138243727868543430661541597118308178834668065648622047467266399631765215570304428166907087154999919562741142198386988720859381760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (745881489132 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (23860503780263718448729895138243727868543430661541597118308178834668065648622047467266399631765215570304428166907087154999919562741142198386988720859381760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-9259179647772977267189840205080042539765874650079602874239371455562217938606631605286626414106915697251016834267268630506002422264851411711447579504409857 : Int) * 745881489132 + (1 : Int) * 23860503780263718448729895138243727868543430661541597118308178834668065648622047467266399631765215570304428166907087154999919562741142198386988720859381760) * (23860503780263718448729895138243727868543430661541597118308178834668065648622047467266399631765215570304428166907087154999919562741142198386988720859381760 : Int) = (-9259179647740987595736764256955897753561297563317312604814386058781295672737681576210464901229883995057912762099022757010811510168580419301776220573138177 : Int) * 23860503780263718448729895138243727868543430661541597118308178834668065648622047467266399631765215570304428166907087154999919562741142198386988720859381760 * 745881489132 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G037082E0LogY * q11EdgeS003G037082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082E0LogY) * q11EdgeS003G037082E0LogP6) / ((1 : Rat) - (q11EdgeS003G037082E0LogY ^ 2))))) + ((q11EdgeS003G037082E0LogUp - q11EdgeS003G037082E0LogDown) / q11EdgeS003G037082E0LogDown)) = N3.frac (-9259179647740987595736764256955897753561297563317312604814386058781295672737681576210464901229883995057912762099022757010811510168580419301776220573138177) (23860503780263718448729895138243727868543430661541597118308178834668065648622047467266399631765215570304428166907087154999919562741142198386988720859381760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G037082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (23860503780263718448729895138243727868543430661541597118308178834668065648622047467266399631765215570304428166907087154999919562741142198386988720859381760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2275514963175174565194119943451283251623480859903487884360139735667044224607662913061752284218331868200724426928242412090293842577089519346903678976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-9259179647740987595736764256955897753561297563317312604814386058781295672737681576210464901229883995057912762099022757010811510168580419301776220573138177 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 23860503780263718448729895138243727868543430661541597118308178834668065648622047467266399631765215570304428166907087154999919562741142198386988720859381760) * (2275514963175174565194119943451283251623480859903487884360139735667044224607662913061752284218331868200724426928242412090293842577089519346903678976000000000000000000000 : Int) = (3848776161036315175794975229129032223474054880881308327978548967899626083300486921491499370812312211439013509392202442228266746563392333130230857719129769600196652547279 : Int) * 23860503780263718448729895138243727868543430661541597118308178834668065648622047467266399631765215570304428166907087154999919562741142198386988720859381760 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G037082E0LogY * q11EdgeS003G037082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082E0LogY) * q11EdgeS003G037082E0LogP6) / ((1 : Rat) - (q11EdgeS003G037082E0LogY ^ 2))))) + ((q11EdgeS003G037082E0LogUp - q11EdgeS003G037082E0LogDown) / q11EdgeS003G037082E0LogDown)) + ((q11EdgeS003G037082E0LogK : Rat) * L2.hi)) = N3.frac (3848776161036315175794975229129032223474054880881308327978548967899626083300486921491499370812312211439013509392202442228266746563392333130230857719129769600196652547279) (2275514963175174565194119943451283251623480859903487884360139735667044224607662913061752284218331868200724426928242412090293842577089519346903678976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2275514963175174565194119943451283251623480859903487884360139735667044224607662913061752284218331868200724426928242412090293842577089519346903678976000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1859699542901 : Int) * 2275514963175174565194119943451283251623480859903487884360139735667044224607662913061752284218331868200724426928242412090293842577089519346903678976000000000000000000000 ≤ (3848776156593369334329582820645862580517878977567856635329248153406825605773831344122767615858568957428532320327801641181357883562550650270105374873298354748515804791601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 174605234694881630018394138756658375565801086120653570091870920719869797683406747909414802580224634729847111317947202482108408536286956644520038267311646475875963109376 rfl
  have hInt115 : (3848776156593369334329582820645862580517878977567856635329248153406825605773831344122767615858568957428532320327801641181357883562550650270105374873298354748515804791601 : Int) * 1099511627776 < ((1859699542901 : Int)+1) * 2275514963175174565194119943451283251623480859903487884360139735667044224607662913061752284218331868200724426928242412090293842577089519346903678976000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2100909728480292935175725804694624876057679773782834314268268814947174426924256165152337481638107233470877315610295209608185434040802562702383640708688353524124036890623 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G037082E0LogY * q11EdgeS003G037082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082E0LogY) * q11EdgeS003G037082E0LogP6) / ((1 : Rat) - (q11EdgeS003G037082E0LogY ^ 2))))) + ((q11EdgeS003G037082E0LogK : Rat) * L2.lo))) = N3.frac (1859699542901) 1099511627776 := root129_rdn_cert (1859699542901 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2275514963175174565194119943451283251623480859903487884360139735667044224607662913061752284218331868200724426928242412090293842577089519346903678976000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1859699545048 : Int)-1) * 2275514963175174565194119943451283251623480859903487884360139735667044224607662913061752284218331868200724426928242412090293842577089519346903678976000000000000000000000 < (3848776161036315175794975229129032223474054880881308327978548967899626083300486921491499370812312211439013509392202442228266746563392333130230857719129769600196652547279 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1990108530993908945359960718996500475936338275210846184493663057366144091642154171280409671483247829202562176474819747888341017709907405627288755420062171965030089621503 rfl
  have hInt119 : (3848776161036315175794975229129032223474054880881308327978548967899626083300486921491499370812312211439013509392202442228266746563392333130230857719129769600196652547279 : Int) * 1099511627776 ≤ (1859699545048 : Int) * 2275514963175174565194119943451283251623480859903487884360139735667044224607662913061752284218331868200724426928242412090293842577089519346903678976000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 285406432181265619834159224454782775687142584692641699866476678300900132965508741781342612735084038998162250453422664201952824867182113719614923555937828034969910378496 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G037082E0LogY * q11EdgeS003G037082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082E0LogY) * q11EdgeS003G037082E0LogP6) / ((1 : Rat) - (q11EdgeS003G037082E0LogY ^ 2))))) + ((q11EdgeS003G037082E0LogUp - q11EdgeS003G037082E0LogDown) / q11EdgeS003G037082E0LogDown)) + ((q11EdgeS003G037082E0LogK : Rat) * L2.hi))) = N3.frac (1859699545048) 1099511627776 := root129_rup_cert (1859699545048 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G037082E0LogPositive.lo = N3.frac (1859699542901) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G037082E0LogPositive.hi = N3.frac (232462443131) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1859699542901 : Int) * 1099511627776 = (1859699542901 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G037082E0LogY * q11EdgeS003G037082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082E0LogY) * q11EdgeS003G037082E0LogP6) / ((1 : Rat) - (q11EdgeS003G037082E0LogY ^ 2))))) + ((q11EdgeS003G037082E0LogK : Rat) * L2.lo))) = q11EdgeS003G037082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1859699545048 : Int) * 137438953472 = (232462443131 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G037082E0LogY * q11EdgeS003G037082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082E0LogY) * q11EdgeS003G037082E0LogP6) / ((1 : Rat) - (q11EdgeS003G037082E0LogY ^ 2))))) + ((q11EdgeS003G037082E0LogUp - q11EdgeS003G037082E0LogDown) / q11EdgeS003G037082E0LogDown)) + ((q11EdgeS003G037082E0LogK : Rat) * L2.hi))) = q11EdgeS003G037082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G037082E0LogValue : QI := ⟨((1859699542901 : Rat) / 1099511627776), ((232462443131 : Rat) / 137438953472)⟩
theorem q11EdgeS003G037082E0LogValue_exact : logI q11EdgeS003G037082E0LogArgument = q11EdgeS003G037082E0LogValue := by
  refine q11LogI082_exact q11EdgeS003G037082E0LogArgument q11EdgeS003G037082E0LogK q11EdgeS003G037082E0LogPositive q11EdgeS003G037082E0LogValue q11EdgeS003G037082E0LogK_exact q11EdgeS003G037082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082E0LogArgument = N3.frac (150972826257019899353868398136227346507964001) (27818825840013550286627689322685000025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27818825840013550286627689322685000025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27818825840013550286627689322685000024999999 rfl
  have hInt7 : (0 : Int) * 27818825840013550286627689322685000025000000 < (150972826257019899353868398136227346507964001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 150972826257019899353868398136227346507964000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G037082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G037082E0LogPositive.lo = N3.frac (1859699542901) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G037082E0LogPositive.hi = N3.frac (232462443131) (137438953472) := rfl
  have hBridge11 : q11EdgeS003G037082E0LogValue.lo = N3.frac (1859699542901) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G037082E0LogValue.hi = N3.frac (232462443131) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1859699542901 : Int) * 1099511627776 = (1859699542901 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G037082E0LogPositive.lo = q11EdgeS003G037082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (232462443131 : Int) * 137438953472 = (232462443131 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS003G037082E0LogPositive.hi = q11EdgeS003G037082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G037082E0AtanMagnitude : Rat := ((11990791805329091982001 : Rat) / 2682114490150000000000)
def q11EdgeS003G037082E0AtanReduced : Rat := ((2682114490150000000000 : Rat) / 11990791805329091982001)
def q11EdgeS003G037082E0AtanRatio : Rat := ((-1262333844729091982001 : Rat) / 50645281711466367928004)
def q11EdgeS003G037082E0AtanDown : Rat := ((-27405331623 : Rat) / 1099511627776)
def q11EdgeS003G037082E0AtanUp : Rat := ((-13702665811 : Rat) / 549755813888)
def q11EdgeS003G037082E0AtanIndex : Nat := 1
theorem q11EdgeS003G037082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G037082E0AtanArgument = q11EdgeS003G037082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS003G037082E0AtanArgument = N3.frac (11990791805329091982001) (2682114490150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt5 : (0 : Int) * 2682114490150000000000 ≤ (11990791805329091982001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11990791805329091982001 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G037082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G037082E0AtanMagnitude = N3.frac (11990791805329091982001) (2682114490150000000000) := rfl
  have hInt8 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11990791805329091982001 : Int) * 2682114490150000000000 = (11990791805329091982001 : Int) * 2682114490150000000000 := rfl
  have hBridge11 : q11EdgeS003G037082E0AtanArgument = q11EdgeS003G037082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G037082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS003G037082E0AtanMagnitude = q11EdgeS003G037082E0AtanReduced := by
  have hBridge1 : q11EdgeS003G037082E0AtanMagnitude = N3.frac (11990791805329091982001) (2682114490150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt5 : (1 : Int) * 2682114490150000000000 < (11990791805329091982001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9308677315179091982000 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G037082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11990791805329091982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11990791805329091982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2682114490150000000000 * (11990791805329091982001 : Int) = (2682114490150000000000 : Int) * 1 * (11990791805329091982001 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G037082E0AtanMagnitude) = N3.frac (2682114490150000000000) (11990791805329091982001) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G037082E0AtanReduced = N3.frac (2682114490150000000000) (11990791805329091982001) := rfl
  have hInt14 : (11990791805329091982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11990791805329091982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2682114490150000000000 : Int) * 11990791805329091982001 = (2682114490150000000000 : Int) * 11990791805329091982001 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G037082E0AtanMagnitude) = q11EdgeS003G037082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G037082E0AtanIndex_exact : atIdx q11EdgeS003G037082E0AtanReduced = q11EdgeS003G037082E0AtanIndex := by
  have hBridge1 : q11EdgeS003G037082E0AtanReduced = N3.frac (2682114490150000000000) (11990791805329091982001) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (11990791805329091982001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11990791805329091982000 rfl
  have hInt12 : (1 : Int) * 11990791805329091982001 ≤ (2682114490150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9466124115870908017999 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G037082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (11990791805329091982001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11990791805329091982000 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2682114490150000000000 : Int) * 8 < (3 : Int) * 11990791805329091982001 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14515459494787275946002 rfl
  have hBridge25 : q11EdgeS003G037082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G037082E0AtanIndex]
theorem q11EdgeS003G037082E0AtanRatio_exact : (q11EdgeS003G037082E0AtanReduced - (q11EdgeS003G037082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS003G037082E0AtanReduced * ((q11EdgeS003G037082E0AtanIndex : Rat) / 4)) = q11EdgeS003G037082E0AtanRatio := by
  have hBridge1 : q11EdgeS003G037082E0AtanReduced = N3.frac (2682114490150000000000) (11990791805329091982001) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G037082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G037082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G037082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G037082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11990791805329091982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47963167221316367928004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2682114490150000000000 : Int) * 4 - (1 : Int) * 11990791805329091982001) * (47963167221316367928004 : Int) = (-1262333844729091982001 : Int) * 11990791805329091982001 * 4 := rfl
  have hBridge16 : (q11EdgeS003G037082E0AtanReduced - ((q11EdgeS003G037082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1262333844729091982001) (47963167221316367928004) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11990791805329091982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11990791805329091982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2682114490150000000000 : Int) * (1 : Int) * (11990791805329091982001 : Int) = (670528622537500000000 : Int) * 11990791805329091982001 * 4 := rfl
  have hBridge22 : (q11EdgeS003G037082E0AtanReduced * ((q11EdgeS003G037082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (670528622537500000000) (11990791805329091982001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11990791805329091982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11990791805329091982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 11990791805329091982001 + (670528622537500000000 : Int) * 1) * (11990791805329091982001 : Int) = (12661320427866591982001 : Int) * 1 * 11990791805329091982001 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G037082E0AtanReduced * ((q11EdgeS003G037082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (12661320427866591982001) (11990791805329091982001) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (47963167221316367928004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11990791805329091982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50645281711466367928004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12661320427866591982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1262333844729091982001 : Int) * 11990791805329091982001 * (50645281711466367928004 : Int) = (-1262333844729091982001 : Int) * 47963167221316367928004 * (12661320427866591982001 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G037082E0AtanReduced - ((q11EdgeS003G037082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G037082E0AtanReduced * ((q11EdgeS003G037082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1262333844729091982001) (50645281711466367928004) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G037082E0AtanRatio = N3.frac (-1262333844729091982001) (50645281711466367928004) := rfl
  have hInt35 : (50645281711466367928004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (50645281711466367928004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1262333844729091982001 : Int) * 50645281711466367928004 = (-1262333844729091982001 : Int) * 50645281711466367928004 := rfl
  have hBridge38 : ((q11EdgeS003G037082E0AtanReduced - ((q11EdgeS003G037082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G037082E0AtanReduced * ((q11EdgeS003G037082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G037082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G037082E0AtanDown_exact : rdn q11EdgeS003G037082E0AtanRatio = q11EdgeS003G037082E0AtanDown := by
  have hBridge1 : q11EdgeS003G037082E0AtanRatio = N3.frac (-1262333844729091982001) (50645281711466367928004) := rfl
  have hInt2 : 0 < (50645281711466367928004 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-27405331623 : Int) * 50645281711466367928004 ≤ (-1262333844729091982001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28172451805931404810716 rfl
  have hInt4 : (-1262333844729091982001 : Int) * 1099511627776 < ((-27405331623 : Int)+1) * 50645281711466367928004 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22472829905534963117287 rfl
  have hBridge5 : (rdn q11EdgeS003G037082E0AtanRatio) = N3.frac (-27405331623) 1099511627776 := root129_rdn_cert (-27405331623 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G037082E0AtanDown = N3.frac (-27405331623) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-27405331623 : Int) * 1099511627776 = (-27405331623 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G037082E0AtanRatio) = q11EdgeS003G037082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G037082E0AtanUp_exact : rup q11EdgeS003G037082E0AtanRatio = q11EdgeS003G037082E0AtanUp := by
  have hBridge1 : q11EdgeS003G037082E0AtanRatio = N3.frac (-1262333844729091982001) (50645281711466367928004) := rfl
  have hInt2 : 0 < (50645281711466367928004 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-27405331622 : Int)-1) * 50645281711466367928004 < (-1262333844729091982001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28172451805931404810715 rfl
  have hInt4 : (-1262333844729091982001 : Int) * 1099511627776 ≤ (-27405331622 : Int) * 50645281711466367928004 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22472829905534963117288 rfl
  have hBridge5 : (rup q11EdgeS003G037082E0AtanRatio) = N3.frac (-27405331622) 1099511627776 := root129_rup_cert (-27405331622 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G037082E0AtanUp = N3.frac (-13702665811) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-27405331622 : Int) * 549755813888 = (-13702665811 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G037082E0AtanRatio) = q11EdgeS003G037082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G037082E0AtanH0 : Rat := ((993960402590964220115752804400216066700392043805008137338209279431208597703587041720716096076712142488409659871201989472717 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G037082E0AtanH1 : Rat := ((822048609089149783127669465076420104628965104265275229770646055770422573810615422119030803512873001 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G037082E0AtanH2 : Rat := ((135986881623353663531394130133073681766404896374985022682567482287863042157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G037082E0AtanH3 : Rat := ((16068753802234184347669013598544821103026150198311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G037082E0AtanH4 : Rat := ((13291424545948621487440775 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G037082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G037082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G037082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G037082E0AtanP1 : Rat := ((751052201366603814129 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G037082E0AtanP2 : Rat := ((564079409177621604127559052391930380028641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G037082E0AtanP3 : Rat := ((423653082008425968601302838362308104608839883988369238860468689 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G037082E0AtanP4 : Rat := ((318185579858174659995360376024527553268823170067498800326843780406058956027980306881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G037082E0AtanP5 : Rat := ((238973980195591393408796409435565916162161833642595088360329427236083974381779356728727971628074503721649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G037082E0AtanP6 : Rat := ((179481933895238099133625350321949463612491907006107662348342646201188756299929359713568739999998684197468983679984328749378721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G037082E0AtanH6_exact : hsum (-q11EdgeS003G037082E0AtanDown ^ 2) 6 0 = q11EdgeS003G037082E0AtanH6 := by
  have hBridge1 : q11EdgeS003G037082E0AtanDown = N3.frac (-27405331623) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27405331623 : Int) * (-27405331623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (751052201366603814129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082E0AtanDown * q11EdgeS003G037082E0AtanDown) = N3.frac (751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082E0AtanDown ^ 2) = (q11EdgeS003G037082E0AtanDown * q11EdgeS003G037082E0AtanDown) := pow_two q11EdgeS003G037082E0AtanDown
  have hBridge8 : (q11EdgeS003G037082E0AtanDown ^ 2) = N3.frac (751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082E0AtanDown ^ 2)) = N3.frac (-751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G037082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G037082E0AtanH5_exact : hsum (-q11EdgeS003G037082E0AtanDown ^ 2) 5 1 = q11EdgeS003G037082E0AtanH5 := by
  have hBridge1 : q11EdgeS003G037082E0AtanDown = N3.frac (-27405331623) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27405331623 : Int) * (-27405331623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (751052201366603814129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082E0AtanDown * q11EdgeS003G037082E0AtanDown) = N3.frac (751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082E0AtanDown ^ 2) = (q11EdgeS003G037082E0AtanDown * q11EdgeS003G037082E0AtanDown) := pow_two q11EdgeS003G037082E0AtanDown
  have hBridge8 : (q11EdgeS003G037082E0AtanDown ^ 2) = N3.frac (751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082E0AtanDown ^ 2)) = N3.frac (-751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-751052201366603814129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G037082E0AtanDown ^ 2)) * q11EdgeS003G037082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G037082E0AtanDown ^ 2)) * q11EdgeS003G037082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G037082E0AtanDown ^ 2)) * q11EdgeS003G037082E0AtanH6)) = q11EdgeS003G037082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082E0AtanDown ^ 2) 5 0 q11EdgeS003G037082E0AtanH6 q11EdgeS003G037082E0AtanH5 q11EdgeS003G037082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_80df53b68122f3fd : q11EdgeS003G037082E0AtanH4 = N3.frac (13291424545948621487440775) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G037082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082E0AtanH4_exact : hsum (-q11EdgeS003G037082E0AtanDown ^ 2) 4 2 = q11EdgeS003G037082E0AtanH4 := by
  have hBridge1 : q11EdgeS003G037082E0AtanDown = N3.frac (-27405331623) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27405331623 : Int) * (-27405331623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (751052201366603814129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082E0AtanDown * q11EdgeS003G037082E0AtanDown) = N3.frac (751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082E0AtanDown ^ 2) = (q11EdgeS003G037082E0AtanDown * q11EdgeS003G037082E0AtanDown) := pow_two q11EdgeS003G037082E0AtanDown
  have hBridge8 : (q11EdgeS003G037082E0AtanDown ^ 2) = N3.frac (751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082E0AtanDown ^ 2)) = N3.frac (-751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082E0AtanH4 = N3.frac (13291424545948621487440775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_80df53b68122f3fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-751052201366603814129 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-751052201366603814129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G037082E0AtanDown ^ 2)) * q11EdgeS003G037082E0AtanH5) = N3.frac (-751052201366603814129) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-751052201366603814129 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13291424545948621487440775 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G037082E0AtanDown ^ 2)) * q11EdgeS003G037082E0AtanH5)) = N3.frac (13291424545948621487440775) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13291424545948621487440775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13291424545948621487440775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G037082E0AtanDown ^ 2)) * q11EdgeS003G037082E0AtanH5)) = q11EdgeS003G037082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082E0AtanDown ^ 2) 4 1 q11EdgeS003G037082E0AtanH5 q11EdgeS003G037082E0AtanH4 q11EdgeS003G037082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_73407e4db74d9031 : q11EdgeS003G037082E0AtanH3 = N3.frac (16068753802234184347669013598544821103026150198311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G037082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082E0AtanH3_exact : hsum (-q11EdgeS003G037082E0AtanDown ^ 2) 3 3 = q11EdgeS003G037082E0AtanH3 := by
  have hBridge1 : q11EdgeS003G037082E0AtanDown = N3.frac (-27405331623) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27405331623 : Int) * (-27405331623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (751052201366603814129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082E0AtanDown * q11EdgeS003G037082E0AtanDown) = N3.frac (751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082E0AtanDown ^ 2) = (q11EdgeS003G037082E0AtanDown * q11EdgeS003G037082E0AtanDown) := pow_two q11EdgeS003G037082E0AtanDown
  have hBridge8 : (q11EdgeS003G037082E0AtanDown ^ 2) = N3.frac (751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082E0AtanDown ^ 2)) = N3.frac (-751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082E0AtanH3 = N3.frac (16068753802234184347669013598544821103026150198311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_73407e4db74d9031
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082E0AtanH4 = N3.frac (13291424545948621487440775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_80df53b68122f3fd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-751052201366603814129 : Int) * (13291424545948621487440775 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1109172629392536081645651619184587598443967775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082E0AtanDown ^ 2)) * q11EdgeS003G037082E0AtanH4) = N3.frac (-1109172629392536081645651619184587598443967775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1109172629392536081645651619184587598443967775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16068753802234184347669013598544821103026150198311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G037082E0AtanDown ^ 2)) * q11EdgeS003G037082E0AtanH4)) = N3.frac (16068753802234184347669013598544821103026150198311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16068753802234184347669013598544821103026150198311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16068753802234184347669013598544821103026150198311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G037082E0AtanDown ^ 2)) * q11EdgeS003G037082E0AtanH4)) = q11EdgeS003G037082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082E0AtanDown ^ 2) 3 2 q11EdgeS003G037082E0AtanH4 q11EdgeS003G037082E0AtanH3 q11EdgeS003G037082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e1f87dd3d29a7197 : q11EdgeS003G037082E0AtanH2 = N3.frac (135986881623353663531394130133073681766404896374985022682567482287863042157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G037082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082E0AtanH2_exact : hsum (-q11EdgeS003G037082E0AtanDown ^ 2) 2 4 = q11EdgeS003G037082E0AtanH2 := by
  have hBridge1 : q11EdgeS003G037082E0AtanDown = N3.frac (-27405331623) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27405331623 : Int) * (-27405331623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (751052201366603814129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082E0AtanDown * q11EdgeS003G037082E0AtanDown) = N3.frac (751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082E0AtanDown ^ 2) = (q11EdgeS003G037082E0AtanDown * q11EdgeS003G037082E0AtanDown) := pow_two q11EdgeS003G037082E0AtanDown
  have hBridge8 : (q11EdgeS003G037082E0AtanDown ^ 2) = N3.frac (751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082E0AtanDown ^ 2)) = N3.frac (-751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082E0AtanH2 = N3.frac (135986881623353663531394130133073681766404896374985022682567482287863042157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e1f87dd3d29a7197
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082E0AtanH3 = N3.frac (16068753802234184347669013598544821103026150198311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_73407e4db74d9031
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-751052201366603814129 : Int) * (16068753802234184347669013598544821103026150198311 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-12068472916385969303955484826208790462272736887527418559239042333736119 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082E0AtanDown ^ 2)) * q11EdgeS003G037082E0AtanH3) = N3.frac (-12068472916385969303955484826208790462272736887527418559239042333736119) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-12068472916385969303955484826208790462272736887527418559239042333736119 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135986881623353663531394130133073681766404896374985022682567482287863042157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G037082E0AtanDown ^ 2)) * q11EdgeS003G037082E0AtanH3)) = N3.frac (135986881623353663531394130133073681766404896374985022682567482287863042157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135986881623353663531394130133073681766404896374985022682567482287863042157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135986881623353663531394130133073681766404896374985022682567482287863042157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G037082E0AtanDown ^ 2)) * q11EdgeS003G037082E0AtanH3)) = q11EdgeS003G037082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082E0AtanDown ^ 2) 2 3 q11EdgeS003G037082E0AtanH3 q11EdgeS003G037082E0AtanH2 q11EdgeS003G037082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6f3e3b7ff294bed0 : q11EdgeS003G037082E0AtanH1 = N3.frac (822048609089149783127669465076420104628965104265275229770646055770422573810615422119030803512873001) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G037082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082E0AtanH1_exact : hsum (-q11EdgeS003G037082E0AtanDown ^ 2) 1 5 = q11EdgeS003G037082E0AtanH1 := by
  have hBridge1 : q11EdgeS003G037082E0AtanDown = N3.frac (-27405331623) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27405331623 : Int) * (-27405331623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (751052201366603814129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082E0AtanDown * q11EdgeS003G037082E0AtanDown) = N3.frac (751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082E0AtanDown ^ 2) = (q11EdgeS003G037082E0AtanDown * q11EdgeS003G037082E0AtanDown) := pow_two q11EdgeS003G037082E0AtanDown
  have hBridge8 : (q11EdgeS003G037082E0AtanDown ^ 2) = N3.frac (751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082E0AtanDown ^ 2)) = N3.frac (-751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082E0AtanH1 = N3.frac (822048609089149783127669465076420104628965104265275229770646055770422573810615422119030803512873001) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6f3e3b7ff294bed0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082E0AtanH2 = N3.frac (135986881623353663531394130133073681766404896374985022682567482287863042157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e1f87dd3d29a7197
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-751052201366603814129 : Int) * (135986881623353663531394130133073681766404896374985022682567482287863042157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-102133246800199531471297266285819831025378947345362219654987747044006871643729879936533319236253 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082E0AtanDown ^ 2)) * q11EdgeS003G037082E0AtanH2) = N3.frac (-102133246800199531471297266285819831025378947345362219654987747044006871643729879936533319236253) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-102133246800199531471297266285819831025378947345362219654987747044006871643729879936533319236253 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822048609089149783127669465076420104628965104265275229770646055770422573810615422119030803512873001 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G037082E0AtanDown ^ 2)) * q11EdgeS003G037082E0AtanH2)) = N3.frac (822048609089149783127669465076420104628965104265275229770646055770422573810615422119030803512873001) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822048609089149783127669465076420104628965104265275229770646055770422573810615422119030803512873001 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822048609089149783127669465076420104628965104265275229770646055770422573810615422119030803512873001 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G037082E0AtanDown ^ 2)) * q11EdgeS003G037082E0AtanH2)) = q11EdgeS003G037082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082E0AtanDown ^ 2) 1 4 q11EdgeS003G037082E0AtanH2 q11EdgeS003G037082E0AtanH1 q11EdgeS003G037082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5fec32ba8b64282a : q11EdgeS003G037082E0AtanH0 = N3.frac (993960402590964220115752804400216066700392043805008137338209279431208597703587041720716096076712142488409659871201989472717) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G037082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082E0AtanH0_exact : hsum (-q11EdgeS003G037082E0AtanDown ^ 2) 0 6 = q11EdgeS003G037082E0AtanH0 := by
  have hBridge1 : q11EdgeS003G037082E0AtanDown = N3.frac (-27405331623) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27405331623 : Int) * (-27405331623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (751052201366603814129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082E0AtanDown * q11EdgeS003G037082E0AtanDown) = N3.frac (751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082E0AtanDown ^ 2) = (q11EdgeS003G037082E0AtanDown * q11EdgeS003G037082E0AtanDown) := pow_two q11EdgeS003G037082E0AtanDown
  have hBridge8 : (q11EdgeS003G037082E0AtanDown ^ 2) = N3.frac (751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082E0AtanDown ^ 2)) = N3.frac (-751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082E0AtanH0 = N3.frac (993960402590964220115752804400216066700392043805008137338209279431208597703587041720716096076712142488409659871201989472717) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5fec32ba8b64282a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082E0AtanH1 = N3.frac (822048609089149783127669465076420104628965104265275229770646055770422573810615422119030803512873001) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6f3e3b7ff294bed0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-751052201366603814129 : Int) * (822048609089149783127669465076420104628965104265275229770646055770422573810615422119030803512873001 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-205800472495586901776076820943504916544686434242915101594572836940736772896818211697364936140922614413061338305795477043 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082E0AtanDown ^ 2)) * q11EdgeS003G037082E0AtanH1) = N3.frac (-205800472495586901776076820943504916544686434242915101594572836940736772896818211697364936140922614413061338305795477043) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-205800472495586901776076820943504916544686434242915101594572836940736772896818211697364936140922614413061338305795477043 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993960402590964220115752804400216066700392043805008137338209279431208597703587041720716096076712142488409659871201989472717 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G037082E0AtanDown ^ 2)) * q11EdgeS003G037082E0AtanH1)) = N3.frac (993960402590964220115752804400216066700392043805008137338209279431208597703587041720716096076712142488409659871201989472717) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993960402590964220115752804400216066700392043805008137338209279431208597703587041720716096076712142488409659871201989472717 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993960402590964220115752804400216066700392043805008137338209279431208597703587041720716096076712142488409659871201989472717 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G037082E0AtanDown ^ 2)) * q11EdgeS003G037082E0AtanH1)) = q11EdgeS003G037082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082E0AtanDown ^ 2) 0 5 q11EdgeS003G037082E0AtanH1 q11EdgeS003G037082E0AtanH0 q11EdgeS003G037082E0AtanH1_exact hBridge33
theorem q11EdgeS003G037082E0AtanP0_exact : (q11EdgeS003G037082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G037082E0AtanP0 := by
  have hBridge1 : q11EdgeS003G037082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G037082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_99320bb7c65a81e0 : q11EdgeS003G037082E0AtanP1 = N3.frac (751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G037082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082E0AtanP1_exact : (q11EdgeS003G037082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G037082E0AtanP1 := by
  have hBridge1 : q11EdgeS003G037082E0AtanP1 = N3.frac (751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_99320bb7c65a81e0
  have hBridge2 : q11EdgeS003G037082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G037082E0AtanDown = N3.frac (-27405331623) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27405331623 : Int) * (-27405331623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (751052201366603814129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G037082E0AtanDown * q11EdgeS003G037082E0AtanDown) = N3.frac (751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082E0AtanDown ^ 2) = (q11EdgeS003G037082E0AtanDown * q11EdgeS003G037082E0AtanDown) := pow_two q11EdgeS003G037082E0AtanDown
  have hBridge10 : (q11EdgeS003G037082E0AtanDown ^ 2) = N3.frac (751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (751052201366603814129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (751052201366603814129 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082E0AtanP0 * (q11EdgeS003G037082E0AtanDown ^ 2)) = N3.frac (751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (751052201366603814129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (751052201366603814129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082E0AtanP0 * (q11EdgeS003G037082E0AtanDown ^ 2)) = q11EdgeS003G037082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082E0AtanDown ^ 2) 0 q11EdgeS003G037082E0AtanP0 q11EdgeS003G037082E0AtanP1 q11EdgeS003G037082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1e546e277eca20bb : q11EdgeS003G037082E0AtanP2 = N3.frac (564079409177621604127559052391930380028641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G037082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082E0AtanP2_exact : (q11EdgeS003G037082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G037082E0AtanP2 := by
  have hBridge1 : q11EdgeS003G037082E0AtanP2 = N3.frac (564079409177621604127559052391930380028641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1e546e277eca20bb
  have hBridge2 : q11EdgeS003G037082E0AtanP1 = N3.frac (751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_99320bb7c65a81e0
  have hBridge3 : q11EdgeS003G037082E0AtanDown = N3.frac (-27405331623) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27405331623 : Int) * (-27405331623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (751052201366603814129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G037082E0AtanDown * q11EdgeS003G037082E0AtanDown) = N3.frac (751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082E0AtanDown ^ 2) = (q11EdgeS003G037082E0AtanDown * q11EdgeS003G037082E0AtanDown) := pow_two q11EdgeS003G037082E0AtanDown
  have hBridge10 : (q11EdgeS003G037082E0AtanDown ^ 2) = N3.frac (751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (751052201366603814129 : Int) * (751052201366603814129 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (564079409177621604127559052391930380028641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082E0AtanP1 * (q11EdgeS003G037082E0AtanDown ^ 2)) = N3.frac (564079409177621604127559052391930380028641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (564079409177621604127559052391930380028641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (564079409177621604127559052391930380028641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082E0AtanP1 * (q11EdgeS003G037082E0AtanDown ^ 2)) = q11EdgeS003G037082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082E0AtanDown ^ 2) 1 q11EdgeS003G037082E0AtanP1 q11EdgeS003G037082E0AtanP2 q11EdgeS003G037082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bb654903051eb304 : q11EdgeS003G037082E0AtanP3 = N3.frac (423653082008425968601302838362308104608839883988369238860468689) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G037082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082E0AtanP3_exact : (q11EdgeS003G037082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G037082E0AtanP3 := by
  have hBridge1 : q11EdgeS003G037082E0AtanP3 = N3.frac (423653082008425968601302838362308104608839883988369238860468689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bb654903051eb304
  have hBridge2 : q11EdgeS003G037082E0AtanP2 = N3.frac (564079409177621604127559052391930380028641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1e546e277eca20bb
  have hBridge3 : q11EdgeS003G037082E0AtanDown = N3.frac (-27405331623) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27405331623 : Int) * (-27405331623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (751052201366603814129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G037082E0AtanDown * q11EdgeS003G037082E0AtanDown) = N3.frac (751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082E0AtanDown ^ 2) = (q11EdgeS003G037082E0AtanDown * q11EdgeS003G037082E0AtanDown) := pow_two q11EdgeS003G037082E0AtanDown
  have hBridge10 : (q11EdgeS003G037082E0AtanDown ^ 2) = N3.frac (751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (564079409177621604127559052391930380028641 : Int) * (751052201366603814129 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (423653082008425968601302838362308104608839883988369238860468689 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082E0AtanP2 * (q11EdgeS003G037082E0AtanDown ^ 2)) = N3.frac (423653082008425968601302838362308104608839883988369238860468689) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (423653082008425968601302838362308104608839883988369238860468689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (423653082008425968601302838362308104608839883988369238860468689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082E0AtanP2 * (q11EdgeS003G037082E0AtanDown ^ 2)) = q11EdgeS003G037082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082E0AtanDown ^ 2) 2 q11EdgeS003G037082E0AtanP2 q11EdgeS003G037082E0AtanP3 q11EdgeS003G037082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6924bc67fab37194 : q11EdgeS003G037082E0AtanP4 = N3.frac (318185579858174659995360376024527553268823170067498800326843780406058956027980306881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G037082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082E0AtanP4_exact : (q11EdgeS003G037082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G037082E0AtanP4 := by
  have hBridge1 : q11EdgeS003G037082E0AtanP4 = N3.frac (318185579858174659995360376024527553268823170067498800326843780406058956027980306881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6924bc67fab37194
  have hBridge2 : q11EdgeS003G037082E0AtanP3 = N3.frac (423653082008425968601302838362308104608839883988369238860468689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bb654903051eb304
  have hBridge3 : q11EdgeS003G037082E0AtanDown = N3.frac (-27405331623) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27405331623 : Int) * (-27405331623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (751052201366603814129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G037082E0AtanDown * q11EdgeS003G037082E0AtanDown) = N3.frac (751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082E0AtanDown ^ 2) = (q11EdgeS003G037082E0AtanDown * q11EdgeS003G037082E0AtanDown) := pow_two q11EdgeS003G037082E0AtanDown
  have hBridge10 : (q11EdgeS003G037082E0AtanDown ^ 2) = N3.frac (751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (423653082008425968601302838362308104608839883988369238860468689 : Int) * (751052201366603814129 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (318185579858174659995360376024527553268823170067498800326843780406058956027980306881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082E0AtanP3 * (q11EdgeS003G037082E0AtanDown ^ 2)) = N3.frac (318185579858174659995360376024527553268823170067498800326843780406058956027980306881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (318185579858174659995360376024527553268823170067498800326843780406058956027980306881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (318185579858174659995360376024527553268823170067498800326843780406058956027980306881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082E0AtanP3 * (q11EdgeS003G037082E0AtanDown ^ 2)) = q11EdgeS003G037082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082E0AtanDown ^ 2) 3 q11EdgeS003G037082E0AtanP3 q11EdgeS003G037082E0AtanP4 q11EdgeS003G037082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b2e16a4647500120 : q11EdgeS003G037082E0AtanP5 = N3.frac (238973980195591393408796409435565916162161833642595088360329427236083974381779356728727971628074503721649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G037082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082E0AtanP5_exact : (q11EdgeS003G037082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G037082E0AtanP5 := by
  have hBridge1 : q11EdgeS003G037082E0AtanP5 = N3.frac (238973980195591393408796409435565916162161833642595088360329427236083974381779356728727971628074503721649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b2e16a4647500120
  have hBridge2 : q11EdgeS003G037082E0AtanP4 = N3.frac (318185579858174659995360376024527553268823170067498800326843780406058956027980306881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6924bc67fab37194
  have hBridge3 : q11EdgeS003G037082E0AtanDown = N3.frac (-27405331623) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27405331623 : Int) * (-27405331623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (751052201366603814129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G037082E0AtanDown * q11EdgeS003G037082E0AtanDown) = N3.frac (751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082E0AtanDown ^ 2) = (q11EdgeS003G037082E0AtanDown * q11EdgeS003G037082E0AtanDown) := pow_two q11EdgeS003G037082E0AtanDown
  have hBridge10 : (q11EdgeS003G037082E0AtanDown ^ 2) = N3.frac (751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (318185579858174659995360376024527553268823170067498800326843780406058956027980306881 : Int) * (751052201366603814129 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (238973980195591393408796409435565916162161833642595088360329427236083974381779356728727971628074503721649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082E0AtanP4 * (q11EdgeS003G037082E0AtanDown ^ 2)) = N3.frac (238973980195591393408796409435565916162161833642595088360329427236083974381779356728727971628074503721649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (238973980195591393408796409435565916162161833642595088360329427236083974381779356728727971628074503721649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (238973980195591393408796409435565916162161833642595088360329427236083974381779356728727971628074503721649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082E0AtanP4 * (q11EdgeS003G037082E0AtanDown ^ 2)) = q11EdgeS003G037082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082E0AtanDown ^ 2) 4 q11EdgeS003G037082E0AtanP4 q11EdgeS003G037082E0AtanP5 q11EdgeS003G037082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ab27264a8d65efcd : q11EdgeS003G037082E0AtanP6 = N3.frac (179481933895238099133625350321949463612491907006107662348342646201188756299929359713568739999998684197468983679984328749378721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G037082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082E0AtanP6_exact : (q11EdgeS003G037082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G037082E0AtanP6 := by
  have hBridge1 : q11EdgeS003G037082E0AtanP6 = N3.frac (179481933895238099133625350321949463612491907006107662348342646201188756299929359713568739999998684197468983679984328749378721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ab27264a8d65efcd
  have hBridge2 : q11EdgeS003G037082E0AtanP5 = N3.frac (238973980195591393408796409435565916162161833642595088360329427236083974381779356728727971628074503721649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b2e16a4647500120
  have hBridge3 : q11EdgeS003G037082E0AtanDown = N3.frac (-27405331623) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27405331623 : Int) * (-27405331623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (751052201366603814129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G037082E0AtanDown * q11EdgeS003G037082E0AtanDown) = N3.frac (751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082E0AtanDown ^ 2) = (q11EdgeS003G037082E0AtanDown * q11EdgeS003G037082E0AtanDown) := pow_two q11EdgeS003G037082E0AtanDown
  have hBridge10 : (q11EdgeS003G037082E0AtanDown ^ 2) = N3.frac (751052201366603814129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (238973980195591393408796409435565916162161833642595088360329427236083974381779356728727971628074503721649 : Int) * (751052201366603814129 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (179481933895238099133625350321949463612491907006107662348342646201188756299929359713568739999998684197468983679984328749378721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082E0AtanP5 * (q11EdgeS003G037082E0AtanDown ^ 2)) = N3.frac (179481933895238099133625350321949463612491907006107662348342646201188756299929359713568739999998684197468983679984328749378721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (179481933895238099133625350321949463612491907006107662348342646201188756299929359713568739999998684197468983679984328749378721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (179481933895238099133625350321949463612491907006107662348342646201188756299929359713568739999998684197468983679984328749378721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082E0AtanP5 * (q11EdgeS003G037082E0AtanDown ^ 2)) = q11EdgeS003G037082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082E0AtanDown ^ 2) 5 q11EdgeS003G037082E0AtanP5 q11EdgeS003G037082E0AtanP6 q11EdgeS003G037082E0AtanP5_exact hBridge19
def q11EdgeS003G037082E0AtanSeries : QI := ⟨((-428101895180801604286732566292826108814099931198031617494468002866692793178471210574055205776376370990898258004052369965641313171691100929736355122228273091463 : Rat) / (5005 * 2 ^ 520)), ((-428101895165177252788613578497334214208563247016584201143496391803425048264261041325308035784395998138158686826767639876182301945544189825110289192017353239673 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G037082E0AtanShifted : QI := ⟨((360529404710845113342486405523724830713814465962126037783019631034621677494744093294691983618127156986232798331915616854015897235206117036316173309701745029412510572053489961 : Rat) / (477313995361328125 * 2 ^ 520)), ((360529404712335167619189028899087760652037455776965380797107797723586996984054306275150320793962350753171292268339424964932071100015274674780324833306090508812376009713424087 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G037082E0AtanPositive : QI := ⟨((2212956481783275602377807485308178734562343967993248681190423571906703797925356988459139228950469577189792799509199807747315619506621624814897872053206681062685948404969466153 : Rat) / (477313995361328125 * 2 ^ 520)), ((2212956481784765656662701768679801759530274965024399091082933885315891887050349138088258140951807469030326676851669191011501887298460001531062589761317104738201768482921813719 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G037082E0AtanValue : QI := ⟨((1485151596009 : Rat) / 1099511627776), ((1485151596011 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_eb376a2b5d4b4233 : q11EdgeS003G037082E0AtanSeries.lo = N3.frac (-428101895180801604286732566292826108814099931198031617494468002866692793178471210574055205776376370990898258004052369965641313171691100929736355122228273091463) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G037082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8e7e059644cbd46b : q11EdgeS003G037082E0AtanSeries.hi = N3.frac (-428101895165177252788613578497334214208563247016584201143496391803425048264261041325308035784395998138158686826767639876182301945544189825110289192017353239673) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G037082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082E0AtanSeries_exact : atser q11EdgeS003G037082E0AtanRatio = q11EdgeS003G037082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G037082E0AtanRatio q11EdgeS003G037082E0AtanDown q11EdgeS003G037082E0AtanUp q11EdgeS003G037082E0AtanH0 q11EdgeS003G037082E0AtanP6 q11EdgeS003G037082E0AtanSeries
    q11EdgeS003G037082E0AtanDown_exact q11EdgeS003G037082E0AtanUp_exact q11EdgeS003G037082E0AtanH0_exact q11EdgeS003G037082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082E0AtanDown = N3.frac (-27405331623) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G037082E0AtanUp = N3.frac (-13702665811) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G037082E0AtanH0 = N3.frac (993960402590964220115752804400216066700392043805008137338209279431208597703587041720716096076712142488409659871201989472717) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5fec32ba8b64282a
  have hBridge7 : q11EdgeS003G037082E0AtanP6 = N3.frac (179481933895238099133625350321949463612491907006107662348342646201188756299929359713568739999998684197468983679984328749378721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ab27264a8d65efcd
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-27405331623 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27405331622 rfl
  have hBridge11 : q11EdgeS003G037082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-27405331623 : Int) * (993960402590964220115752804400216066700392043805008137338209279431208597703587041720716096076712142488409659871201989472717 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-27239814453135962875599773050880174920776931344586990751967153811788144435755599135001761162016225512405695162646925989117164295829691 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G037082E0AtanDown * q11EdgeS003G037082E0AtanH0) = N3.frac (-27239814453135962875599773050880174920776931344586990751967153811788144435755599135001761162016225512405695162646925989117164295829691) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G037082E0AtanDown) = N3.frac (27405331623) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-27405331623) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (27405331623 : Int) * (179481933895238099133625350321949463612491907006107662348342646201188756299929359713568739999998684197468983679984328749378721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4918761918736364247301151715812574866147312276906057573097641163576939043218494554424407612506228959995287115006745436819776704224594183 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G037082E0AtanDown) * q11EdgeS003G037082E0AtanP6) = N3.frac (4918761918736364247301151715812574866147312276906057573097641163576939043218494554424407612506228959995287115006745436819776704224594183) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4918761918736364247301151715812574866147312276906057573097641163576939043218494554424407612506228959995287115006745436819776704224594183 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4918761918736364247301151715812574866147312276906057573097641163576939043218494554424407612506228959995287115006745436819776704224594183 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G037082E0AtanDown) * q11EdgeS003G037082E0AtanP6) / (13 : Rat)) = N3.frac (4918761918736364247301151715812574866147312276906057573097641163576939043218494554424407612506228959995287115006745436819776704224594183) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-27239814453135962875599773050880174920776931344586990751967153811788144435755599135001761162016225512405695162646925989117164295829691 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4918761918736364247301151715812574866147312276906057573097641163576939043218494554424407612506228959995287115006745436819776704224594183 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-428101895180801604286732566292826108814099931198031617494468002866692793178471210574055205776376370990898258004052369965641313171691100929736355122228273091463 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G037082E0AtanDown * q11EdgeS003G037082E0AtanH0) - (((-q11EdgeS003G037082E0AtanDown) * q11EdgeS003G037082E0AtanP6) / (13 : Rat))) = N3.frac (-428101895180801604286732566292826108814099931198031617494468002866692793178471210574055205776376370990898258004052369965641313171691100929736355122228273091463) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-27239814453135962875599773050880174920776931344586990751967153811788144435755599135001761162016225512405695162646925989117164295829691 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4918761918736364247301151715812574866147312276906057573097641163576939043218494554424407612506228959995287115006745436819776704224594183 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-428101895180801604282945119615399108343678044376855934847534572413475128847186026878100962713098130183991464142422573666444942093135906943385127059975335570553 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G037082E0AtanDown * q11EdgeS003G037082E0AtanH0) + (((-q11EdgeS003G037082E0AtanDown) * q11EdgeS003G037082E0AtanP6) / (13 : Rat))) = N3.frac (-428101895180801604282945119615399108343678044376855934847534572413475128847186026878100962713098130183991464142422573666444942093135906943385127059975335570553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-13702665811 : Int) * 1099511627776 - (-27405331623 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G037082E0AtanUp - q11EdgeS003G037082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-428101895180801604282945119615399108343678044376855934847534572413475128847186026878100962713098130183991464142422573666444942093135906943385127059975335570553 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-428101895165177252788613578497334214208563247016584201143496391803425048264261041325308035784395998138158686826767639876182301945544189825110289192017353239673 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G037082E0AtanDown * q11EdgeS003G037082E0AtanH0) + (((-q11EdgeS003G037082E0AtanDown) * q11EdgeS003G037082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G037082E0AtanUp - q11EdgeS003G037082E0AtanDown)) = N3.frac (-428101895165177252788613578497334214208563247016584201143496391803425048264261041325308035784395998138158686826767639876182301945544189825110289192017353239673) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G037082E0AtanSeries.lo = N3.frac (-428101895180801604286732566292826108814099931198031617494468002866692793178471210574055205776376370990898258004052369965641313171691100929736355122228273091463) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb376a2b5d4b4233
  have hBridge53 : q11EdgeS003G037082E0AtanSeries.hi = N3.frac (-428101895165177252788613578497334214208563247016584201143496391803425048264261041325308035784395998138158686826767639876182301945544189825110289192017353239673) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e7e059644cbd46b
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-428101895180801604286732566292826108814099931198031617494468002866692793178471210574055205776376370990898258004052369965641313171691100929736355122228273091463 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-428101895180801604286732566292826108814099931198031617494468002866692793178471210574055205776376370990898258004052369965641313171691100929736355122228273091463 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G037082E0AtanDown * q11EdgeS003G037082E0AtanH0) - (((-q11EdgeS003G037082E0AtanDown) * q11EdgeS003G037082E0AtanP6) / (13 : Rat))) = q11EdgeS003G037082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-428101895165177252788613578497334214208563247016584201143496391803425048264261041325308035784395998138158686826767639876182301945544189825110289192017353239673 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-428101895165177252788613578497334214208563247016584201143496391803425048264261041325308035784395998138158686826767639876182301945544189825110289192017353239673 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G037082E0AtanDown * q11EdgeS003G037082E0AtanH0) + (((-q11EdgeS003G037082E0AtanDown) * q11EdgeS003G037082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G037082E0AtanUp - q11EdgeS003G037082E0AtanDown)) = q11EdgeS003G037082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_f443e634a213e3ea : q11EdgeS003G037082E0AtanShifted.lo = N3.frac (360529404710845113342486405523724830713814465962126037783019631034621677494744093294691983618127156986232798331915616854015897235206117036316173309701745029412510572053489961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G037082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0d7de6154cd50e20 : q11EdgeS003G037082E0AtanShifted.hi = N3.frac (360529404712335167619189028899087760652037455776965380797107797723586996984054306275150320793962350753171292268339424964932071100015274674780324833306090508812376009713424087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G037082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082E0AtanShifted_exact : atanS q11EdgeS003G037082E0AtanReduced = q11EdgeS003G037082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G037082E0AtanReduced q11EdgeS003G037082E0AtanRatio q11EdgeS003G037082E0AtanIndex q11EdgeS003G037082E0AtanSeries q11EdgeS003G037082E0AtanShifted
    q11EdgeS003G037082E0AtanIndex_exact q11EdgeS003G037082E0AtanRatio_exact q11EdgeS003G037082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G037082E0AtanSeries.lo = N3.frac (-428101895180801604286732566292826108814099931198031617494468002866692793178471210574055205776376370990898258004052369965641313171691100929736355122228273091463) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb376a2b5d4b4233
  have hBridge9 : q11EdgeS003G037082E0AtanSeries.hi = N3.frac (-428101895165177252788613578497334214208563247016584201143496391803425048264261041325308035784395998138158686826767639876182301945544189825110289192017353239673) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e7e059644cbd46b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-428101895180801604286732566292826108814099931198031617494468002866692793178471210574055205776376370990898258004052369965641313171691100929736355122228273091463 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (360529404710845113342486405523724830713814465962126037783019631034621677494744093294691983618127156986232798331915616854015897235206117036316173309701745029412510572053489961 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G037082E0AtanSeries.lo) = N3.frac (360529404710845113342486405523724830713814465962126037783019631034621677494744093294691983618127156986232798331915616854015897235206117036316173309701745029412510572053489961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-428101895165177252788613578497334214208563247016584201143496391803425048264261041325308035784395998138158686826767639876182301945544189825110289192017353239673 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (360529404712335167619189028899087760652037455776965380797107797723586996984054306275150320793962350753171292268339424964932071100015274674780324833306090508812376009713424087 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G037082E0AtanSeries.hi) = N3.frac (360529404712335167619189028899087760652037455776965380797107797723586996984054306275150320793962350753171292268339424964932071100015274674780324833306090508812376009713424087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G037082E0AtanShifted.lo = N3.frac (360529404710845113342486405523724830713814465962126037783019631034621677494744093294691983618127156986232798331915616854015897235206117036316173309701745029412510572053489961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f443e634a213e3ea
  have hBridge21 : q11EdgeS003G037082E0AtanShifted.hi = N3.frac (360529404712335167619189028899087760652037455776965380797107797723586996984054306275150320793962350753171292268339424964932071100015274674780324833306090508812376009713424087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d7de6154cd50e20
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (360529404710845113342486405523724830713814465962126037783019631034621677494744093294691983618127156986232798331915616854015897235206117036316173309701745029412510572053489961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (360529404710845113342486405523724830713814465962126037783019631034621677494744093294691983618127156986232798331915616854015897235206117036316173309701745029412510572053489961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G037082E0AtanSeries.lo) = q11EdgeS003G037082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (360529404712335167619189028899087760652037455776965380797107797723586996984054306275150320793962350753171292268339424964932071100015274674780324833306090508812376009713424087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (360529404712335167619189028899087760652037455776965380797107797723586996984054306275150320793962350753171292268339424964932071100015274674780324833306090508812376009713424087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G037082E0AtanSeries.hi) = q11EdgeS003G037082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G037082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4d70740397941d91 : q11EdgeS003G037082E0AtanPositive.lo = N3.frac (2212956481783275602377807485308178734562343967993248681190423571906703797925356988459139228950469577189792799509199807747315619506621624814897872053206681062685948404969466153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G037082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_61156f0a65a3a523 : q11EdgeS003G037082E0AtanPositive.hi = N3.frac (2212956481784765656662701768679801759530274965024399091082933885315891887050349138088258140951807469030326676851669191011501887298460001531062589761317104738201768482921813719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G037082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082E0AtanPositive_exact : atanP q11EdgeS003G037082E0AtanMagnitude = q11EdgeS003G037082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G037082E0AtanMagnitude q11EdgeS003G037082E0AtanReduced q11EdgeS003G037082E0AtanShifted q11EdgeS003G037082E0AtanPositive
    q11EdgeS003G037082E0AtanReduced_exact q11EdgeS003G037082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082E0AtanMagnitude = N3.frac (11990791805329091982001) (2682114490150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt7 : (1 : Int) * 2682114490150000000000 < (11990791805329091982001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9308677315179091982000 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G037082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G037082E0AtanShifted.lo = N3.frac (360529404710845113342486405523724830713814465962126037783019631034621677494744093294691983618127156986232798331915616854015897235206117036316173309701745029412510572053489961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f443e634a213e3ea
  have hBridge24 : q11EdgeS003G037082E0AtanShifted.hi = N3.frac (360529404712335167619189028899087760652037455776965380797107797723586996984054306275150320793962350753171292268339424964932071100015274674780324833306090508812376009713424087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d7de6154cd50e20
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (360529404712335167619189028899087760652037455776965380797107797723586996984054306275150320793962350753171292268339424964932071100015274674780324833306090508812376009713424087 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2212956481783275602377807485308178734562343967993248681190423571906703797925356988459139228950469577189792799509199807747315619506621624814897872053206681062685948404969466153 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G037082E0AtanShifted.hi) = N3.frac (2212956481783275602377807485308178734562343967993248681190423571906703797925356988459139228950469577189792799509199807747315619506621624814897872053206681062685948404969466153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (360529404710845113342486405523724830713814465962126037783019631034621677494744093294691983618127156986232798331915616854015897235206117036316173309701745029412510572053489961 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2212956481784765656662701768679801759530274965024399091082933885315891887050349138088258140951807469030326676851669191011501887298460001531062589761317104738201768482921813719 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G037082E0AtanShifted.lo) = N3.frac (2212956481784765656662701768679801759530274965024399091082933885315891887050349138088258140951807469030326676851669191011501887298460001531062589761317104738201768482921813719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G037082E0AtanPositive.lo = N3.frac (2212956481783275602377807485308178734562343967993248681190423571906703797925356988459139228950469577189792799509199807747315619506621624814897872053206681062685948404969466153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d70740397941d91
  have hBridge46 : q11EdgeS003G037082E0AtanPositive.hi = N3.frac (2212956481784765656662701768679801759530274965024399091082933885315891887050349138088258140951807469030326676851669191011501887298460001531062589761317104738201768482921813719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61156f0a65a3a523
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2212956481783275602377807485308178734562343967993248681190423571906703797925356988459139228950469577189792799509199807747315619506621624814897872053206681062685948404969466153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2212956481783275602377807485308178734562343967993248681190423571906703797925356988459139228950469577189792799509199807747315619506621624814897872053206681062685948404969466153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G037082E0AtanShifted.hi) = q11EdgeS003G037082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2212956481784765656662701768679801759530274965024399091082933885315891887050349138088258140951807469030326676851669191011501887298460001531062589761317104738201768482921813719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2212956481784765656662701768679801759530274965024399091082933885315891887050349138088258140951807469030326676851669191011501887298460001531062589761317104738201768482921813719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G037082E0AtanShifted.lo) = q11EdgeS003G037082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G037082E0AtanValue_exact : atanI q11EdgeS003G037082E0AtanArgument = q11EdgeS003G037082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G037082E0AtanArgument q11EdgeS003G037082E0AtanMagnitude q11EdgeS003G037082E0AtanPositive q11EdgeS003G037082E0AtanValue
    q11EdgeS003G037082E0AtanMagnitude_exact q11EdgeS003G037082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082E0AtanArgument = N3.frac (11990791805329091982001) (2682114490150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt7 : (0 : Int) * 2682114490150000000000 ≤ (11990791805329091982001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11990791805329091982001 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G037082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G037082E0AtanPositive.lo = N3.frac (2212956481783275602377807485308178734562343967993248681190423571906703797925356988459139228950469577189792799509199807747315619506621624814897872053206681062685948404969466153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d70740397941d91
  have hBridge10 : q11EdgeS003G037082E0AtanPositive.hi = N3.frac (2212956481784765656662701768679801759530274965024399091082933885315891887050349138088258140951807469030326676851669191011501887298460001531062589761317104738201768482921813719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61156f0a65a3a523
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1485151596009 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2212956481783275602377807485308178734562343967993248681190423571906703797925356988459139228950469577189792799509199807747315619506621624814897872053206681062685948404969466153 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1227627933879006998898751064952894164109477542973557200003798021450890179438738410576261241228602445167675058695882353727880646157166224634393401695908433430328577462766665728 rfl
  have hInt13 : (2212956481783275602377807485308178734562343967993248681190423571906703797925356988459139228950469577189792799509199807747315619506621624814897872053206681062685948404969466153 : Int) * 1099511627776 < ((1485151596009 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 410704065373012007042850378309319211574951801070996727132589308281224785661801204142815439980512585486343726709961461812232590744049414588797526362574254569671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G037082E0AtanPositive.lo) = N3.frac (1485151596009) 1099511627776 := root129_rdn_cert (1485151596009 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1485151596011 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2212956481784765656662701768679801759530274965024399091082933885315891887050349138088258140951807469030326676851669191011501887298460001531062589761317104738201768482921813719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1227627946885705150967391331221581532991858757732631160271726520089857176272088419114311907393119508204892881538294082058222119951716884395226446256833915779257458715938258943 rfl
  have hInt17 : (2212956481784765656662701768679801759530274965024399091082933885315891887050349138088258140951807469030326676851669191011501887298460001531062589761317104738201768482921813719 : Int) * 1099511627776 ≤ (1485151596011 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 410704052366313854974210112040631842692570586311922766864660809642257788828451195604764773815995522449125903867549733481891116949498754827964481801648772220742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G037082E0AtanPositive.hi) = N3.frac (1485151596011) 1099511627776 := root129_rup_cert (1485151596011 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G037082E0AtanValue.lo = N3.frac (1485151596009) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G037082E0AtanValue.hi = N3.frac (1485151596011) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1485151596009 : Int) * 1099511627776 = (1485151596009 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G037082E0AtanPositive.lo) = q11EdgeS003G037082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1485151596011 : Int) * 1099511627776 = (1485151596011 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G037082E0AtanPositive.hi) = q11EdgeS003G037082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G037082E0 : EV := ⟨⟨((46189686653 : Rat) / 137438953472), ((369517495667 : Rat) / 1099511627776)⟩, ⟨((1859699542901 : Rat) / 2199023255552), ((232462443131 : Rat) / 274877906944)⟩, ⟨((1485151596009 : Rat) / 1099511627776), ((1485151596011 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G037082E0AtU_exact : edge q11EdgeS003G037082E0U q11EdgeS003G037082Y = q11EdgeS003G037082E0 := by
  refine q11Edge082_exact q11EdgeS003G037082E0U q11EdgeS003G037082Y q11EdgeS003G037082E0LogArgument q11EdgeS003G037082E0AtanArgument q11EdgeS003G037082E0LogValue q11EdgeS003G037082E0AtanValue q11EdgeS003G037082E0
    q11EdgeS003G037082E0LogArgument_exact q11EdgeS003G037082E0AtanArgument_exact q11EdgeS003G037082E0LogValue_exact q11EdgeS003G037082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082E0U = N3.frac (11990791805329091982001) (5274355490485406245000) := rfl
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
  have hInt18 : (0 : Int) * 5274355490485406245000 ≤ (11990791805329091982001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11990791805329091982001 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G037082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1054871098097081249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1054871098097081248 rfl
  have hInt22 : (0 : Int) * 1054871098097081249 ≤ (536422898030000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 536422898030000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G037082E0LogValue.lo = N3.frac (1859699542901) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G037082E0LogValue.hi = N3.frac (232462443131) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1859699542901 : Int) * (2199023255552 : Int) = (1859699542901 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082E0LogValue.lo) = N3.frac (1859699542901) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (232462443131 : Int) * (274877906944 : Int) = (232462443131 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082E0LogValue.hi) = N3.frac (232462443131) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G037082E0AtanValue.lo = N3.frac (1485151596009) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G037082E0AtanValue.hi = N3.frac (1485151596011) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1859699542901 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-339323712651 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082E0LogValue.lo) - (1 : Rat)) = N3.frac (-339323712651) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11598430381625783801625171722240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (11990791805329091982001 : Int) * (-339323712651 : Int) * (11598430381625783801625171722240000 : Int) = (-4068759993009454338191255387994651 : Int) * 5274355490485406245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082E0LogValue.lo) - (1 : Rat))) = N3.frac (-4068759993009454338191255387994651) (11598430381625783801625171722240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9061273735645143595019665408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (536422898030000000 : Int) * (1485151596009 : Int) * (9061273735645143595019665408 : Int) = (6223979087070527827830234375 : Int) * 1054871098097081249 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G037082Y * q11EdgeS003G037082E0AtanValue.lo) = N3.frac (6223979087070527827830234375) (9061273735645143595019665408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11598430381625783801625171722240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9061273735645143595019665408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11598430381625783801625171722240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4068759993009454338191255387994651 : Int) * 9061273735645143595019665408 + (6223979087070527827830234375 : Int) * 11598430381625783801625171722240000) * (11598430381625783801625171722240000 : Int) = (3897933238440821281431444612005349 : Int) * 11598430381625783801625171722240000 * 9061273735645143595019665408 := rfl
  have hBridge57 : ((q11EdgeS003G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082E0AtanValue.lo)) = N3.frac (3897933238440821281431444612005349) (11598430381625783801625171722240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((232462443131 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-42415463813 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082E0LogValue.hi) - (1 : Rat)) = N3.frac (-42415463813) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1449803797703222975203146465280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (11990791805329091982001 : Int) * (-42415463813 : Int) * (1449803797703222975203146465280000 : Int) = (-508594995908153041518711862829813 : Int) * 5274355490485406245000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS003G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082E0LogValue.hi) - (1 : Rat))) = N3.frac (-508594995908153041518711862829813) (1449803797703222975203146465280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9061273735645143595019665408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (536422898030000000 : Int) * (1485151596011 : Int) * (9061273735645143595019665408 : Int) = (6223979087078909435611953125 : Int) * 1054871098097081249 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G037082Y * q11EdgeS003G037082E0AtanValue.hi) = N3.frac (6223979087078909435611953125) (9061273735645143595019665408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1449803797703222975203146465280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9061273735645143595019665408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1449803797703222975203146465280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-508594995908153041518711862829813 : Int) * 9061273735645143595019665408 + (6223979087078909435611953125 : Int) * 1449803797703222975203146465280000) * (1449803797703222975203146465280000 : Int) = (487241658024472468179200637170187 : Int) * 1449803797703222975203146465280000 * 9061273735645143595019665408 := rfl
  have hBridge77 : ((q11EdgeS003G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082E0AtanValue.hi)) = N3.frac (487241658024472468179200637170187) (1449803797703222975203146465280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11598430381625783801625171722240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (369517493224 : Int) * 11598430381625783801625171722240000 ≤ (3897933238440821281431444612005349 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8801243372271516636530420507213824 rfl
  have hInt80 : (3897933238440821281431444612005349 : Int) * 1099511627776 < ((369517493224 : Int)+1) * 11598430381625783801625171722240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2797187009354267165094751215026175 rfl
  have hBridge81 : (rdn ((q11EdgeS003G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082E0AtanValue.lo))) = N3.frac (369517493224) 1099511627776 := root129_rdn_cert (369517493224 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1449803797703222975203146465280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((369517495667 : Int)-1) * 1449803797703222975203146465280000 < (487241658024472468179200637170187 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 413819437548955987823059231834111 rfl
  have hInt84 : (487241658024472468179200637170187 : Int) * 1099511627776 ≤ (369517495667 : Int) * 1449803797703222975203146465280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1035984360154266987380087233445888 rfl
  have hBridge85 : (rup ((q11EdgeS003G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082E0AtanValue.hi))) = N3.frac (369517495667) 1099511627776 := root129_rup_cert (369517495667 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G037082E0.g.lo = N3.frac (46189686653) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (369517493224 : Int) * 137438953472 = (46189686653 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082E0AtanValue.lo))) = q11EdgeS003G037082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G037082E0.g.hi = N3.frac (369517495667) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (369517495667 : Int) * 1099511627776 = (369517495667 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082E0AtanValue.hi))) = q11EdgeS003G037082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G037082E0.l.lo = N3.frac (1859699542901) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1859699542901 : Int) * 2199023255552 = (1859699542901 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082E0LogValue.lo) = q11EdgeS003G037082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G037082E0.l.hi = N3.frac (232462443131) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (232462443131 : Int) * 274877906944 = (232462443131 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082E0LogValue.hi) = q11EdgeS003G037082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G037082E0.a.lo = N3.frac (1485151596009) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1485151596009 : Int) * 1099511627776 = (1485151596009 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G037082E0AtanValue.lo = q11EdgeS003G037082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G037082E0.a.hi = N3.frac (1485151596011) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1485151596011 : Int) * 1099511627776 = (1485151596011 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G037082E0AtanValue.hi = q11EdgeS003G037082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G037082E0_exact : edge (q11EdgeS003G037082X) q11EdgeS003G037082Y = q11EdgeS003G037082E0 := by
  rw [q11EdgeS003G037082E0U_exact]
  exact q11EdgeS003G037082E0AtU_exact

end Li2Lean.P0.Q11Data
end
