/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G009.Coordinates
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
def q11EdgeS002G009082E0U : Rat := ((751778123299096617361 : Rat) / 313977208394829445000)
def q11EdgeS002G009082E0LogArgument : Rat := ((567591168090900807693968623322792446604321 : Rat) / 98581687391410157710469410639008025000000)
def q11EdgeS002G009082E0AtanArgument : Rat := ((15995279219129715263 : Rat) / 1046847737500000000)
theorem q11EdgeS002G009082E0U_exact : q11EdgeS002G009082X = q11EdgeS002G009082E0U := by
  have hBridge1 : q11EdgeS002G009082X = N3.frac (751778123299096617361) (313977208394829445000) := rfl
  have hBridge2 : q11EdgeS002G009082E0U = N3.frac (751778123299096617361) (313977208394829445000) := rfl
  have hInt3 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (751778123299096617361 : Int) * 313977208394829445000 = (751778123299096617361 : Int) * 313977208394829445000 := rfl
  have hBridge6 : q11EdgeS002G009082X = q11EdgeS002G009082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS002G009082E0LogArgument_exact : q11EdgeS002G009082E0U ^ 2 + q11EdgeS002G009082Y ^ 2 = q11EdgeS002G009082E0LogArgument := by
  have hBridge1 : q11EdgeS002G009082E0U = N3.frac (751778123299096617361) (313977208394829445000) := rfl
  have hInt2 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (751778123299096617361 : Int) * (751778123299096617361 : Int) * (98581687391410157710469410639008025000000 : Int) = (565170346671111716280062373322792446604321 : Int) * 313977208394829445000 * 313977208394829445000 := rfl
  have hBridge6 : (q11EdgeS002G009082E0U * q11EdgeS002G009082E0U) = N3.frac (565170346671111716280062373322792446604321) (98581687391410157710469410639008025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082E0U ^ 2) = (q11EdgeS002G009082E0U * q11EdgeS002G009082E0U) := pow_two q11EdgeS002G009082E0U
  have hBridge8 : (q11EdgeS002G009082E0U ^ 2) = N3.frac (565170346671111716280062373322792446604321) (98581687391410157710469410639008025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082Y = N3.frac (9840368732500000) (62795441678965889) := rfl
  have hInt10 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3943267495656406308418776425560321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9840368732500000 : Int) * (9840368732500000 : Int) * (3943267495656406308418776425560321 : Int) = (96832856791563656556250000000000 : Int) * 62795441678965889 * 62795441678965889 := rfl
  have hBridge14 : (q11EdgeS002G009082Y * q11EdgeS002G009082Y) = N3.frac (96832856791563656556250000000000) (3943267495656406308418776425560321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G009082Y ^ 2) = (q11EdgeS002G009082Y * q11EdgeS002G009082Y) := pow_two q11EdgeS002G009082Y
  have hBridge16 : (q11EdgeS002G009082Y ^ 2) = N3.frac (96832856791563656556250000000000) (3943267495656406308418776425560321) := hBridge15.trans hBridge14
  have hInt17 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3943267495656406308418776425560321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((565170346671111716280062373322792446604321 : Int) * 3943267495656406308418776425560321 + (96832856791563656556250000000000 : Int) * 98581687391410157710469410639008025000000) * (98581687391410157710469410639008025000000 : Int) = (567591168090900807693968623322792446604321 : Int) * 98581687391410157710469410639008025000000 * 3943267495656406308418776425560321 := rfl
  have hBridge21 : ((q11EdgeS002G009082E0U ^ 2) + (q11EdgeS002G009082Y ^ 2)) = N3.frac (567591168090900807693968623322792446604321) (98581687391410157710469410639008025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G009082E0LogArgument = N3.frac (567591168090900807693968623322792446604321) (98581687391410157710469410639008025000000) := rfl
  have hInt23 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (567591168090900807693968623322792446604321 : Int) * 98581687391410157710469410639008025000000 = (567591168090900807693968623322792446604321 : Int) * 98581687391410157710469410639008025000000 := rfl
  have hBridge26 : ((q11EdgeS002G009082E0U ^ 2) + (q11EdgeS002G009082Y ^ 2)) = q11EdgeS002G009082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G009082E0AtanArgument_exact : q11EdgeS002G009082E0U / q11EdgeS002G009082Y = q11EdgeS002G009082E0AtanArgument := by
  have hBridge1 : q11EdgeS002G009082E0U = N3.frac (751778123299096617361) (313977208394829445000) := rfl
  have hBridge2 : q11EdgeS002G009082Y = N3.frac (9840368732500000) (62795441678965889) := rfl
  have hInt3 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1046847737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (9840368732500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (751778123299096617361 : Int) * 62795441678965889 * (1046847737500000000 : Int) = (15995279219129715263 : Int) * 313977208394829445000 * (9840368732500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G009082E0U / q11EdgeS002G009082Y) = N3.frac (15995279219129715263) (1046847737500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G009082E0AtanArgument = N3.frac (15995279219129715263) (1046847737500000000) := rfl
  have hInt10 : (1046847737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1046847737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15995279219129715263 : Int) * 1046847737500000000 = (15995279219129715263 : Int) * 1046847737500000000 := rfl
  have hBridge13 : (q11EdgeS002G009082E0U / q11EdgeS002G009082Y) = q11EdgeS002G009082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G009082E0LogK : Int := 3
def q11EdgeS002G009082E0LogDown : Rat := ((49457167329 : Rat) / 68719476736)
def q11EdgeS002G009082E0LogUp : Rat := ((791314677265 : Rat) / 1099511627776)
def q11EdgeS002G009082E0LogY : Rat := ((-19262309407 : Rat) / 118176644065)
theorem q11EdgeS002G009082E0LogK_exact : logRed q11EdgeS002G009082E0LogArgument = q11EdgeS002G009082E0LogK := by
  have hBridge1 : q11EdgeS002G009082E0LogArgument = N3.frac (567591168090900807693968623322792446604321) (98581687391410157710469410639008025000000) := rfl
  have hInt2 : (98581687391410157710469410639008025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (48510299179801340731270544711442854050081 : Int) * 567591168090900807693968623322792446604321 + (-279301542755918241403968407319383266563301 : Int) * 98581687391410157710469410639008025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G009082E0LogArgument.num = (567591168090900807693968623322792446604321 : Int) ∧ q11EdgeS002G009082E0LogArgument.den = (98581687391410157710469410639008025000000 : Nat) := N3.canonical hInt2 (48510299179801340731270544711442854050081) (-279301542755918241403968407319383266563301) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 567591168090900807693968623322792446604321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (567591168090900807693968623322792446604321 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 567591168090900807693968623322792446604321 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98581687391410157710469410639008025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98581687391410157710469410639008025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98581687391410157710469410639008025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (394326749565640630841877642556032100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (567591168090900807693968623322792446604321 : Int) * 1 * (394326749565640630841877642556032100000000 : Int) = (567591168090900807693968623322792446604321 : Int) * 98581687391410157710469410639008025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G009082E0LogArgument / pow2z (2 : Int)) = N3.frac (567591168090900807693968623322792446604321) (394326749565640630841877642556032100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (394326749565640630841877642556032100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394326749565640630841877642556032099999999 rfl
  have hInt41 : (4 : Int) * 394326749565640630841877642556032100000000 < (567591168090900807693968623322792446604321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125466506010139899714395299744248939812962 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G009082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G009082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G009082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 567591168090900807693968623322792446604321 : Int) - (Nat.log2 98581687391410157710469410639008025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G009082E0LogArgument (2) he hBridge42
theorem q11EdgeS002G009082E0LogDown_exact : rdn (q11EdgeS002G009082E0LogArgument / pow2z q11EdgeS002G009082E0LogK) = q11EdgeS002G009082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G009082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G009082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G009082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082E0LogArgument = N3.frac (567591168090900807693968623322792446604321) (98581687391410157710469410639008025000000) := rfl
  have hInt10 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (788653499131281261683755285112064200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (567591168090900807693968623322792446604321 : Int) * 1 * (788653499131281261683755285112064200000000 : Int) = (567591168090900807693968623322792446604321 : Int) * 98581687391410157710469410639008025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082E0LogArgument / pow2z q11EdgeS002G009082E0LogK) = N3.frac (567591168090900807693968623322792446604321) (788653499131281261683755285112064200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (788653499131281261683755285112064200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (791314677264 : Int) * 788653499131281261683755285112064200000000 ≤ (567591168090900807693968623322792446604321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 713441445657043217105934351866197705220096 rfl
  have hInt18 : (567591168090900807693968623322792446604321 : Int) * 1099511627776 < ((791314677264 : Int)+1) * 788653499131281261683755285112064200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75212053474238044577820933245866494779903 rfl
  have hBridge19 : (rdn (q11EdgeS002G009082E0LogArgument / pow2z q11EdgeS002G009082E0LogK)) = N3.frac (791314677264) 1099511627776 := root129_rdn_cert (791314677264 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G009082E0LogDown = N3.frac (49457167329) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (791314677264 : Int) * 68719476736 = (49457167329 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G009082E0LogArgument / pow2z q11EdgeS002G009082E0LogK)) = q11EdgeS002G009082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G009082E0LogUp_exact : rup (q11EdgeS002G009082E0LogArgument / pow2z q11EdgeS002G009082E0LogK) = q11EdgeS002G009082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G009082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G009082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G009082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082E0LogArgument = N3.frac (567591168090900807693968623322792446604321) (98581687391410157710469410639008025000000) := rfl
  have hInt10 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (788653499131281261683755285112064200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (567591168090900807693968623322792446604321 : Int) * 1 * (788653499131281261683755285112064200000000 : Int) = (567591168090900807693968623322792446604321 : Int) * 98581687391410157710469410639008025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082E0LogArgument / pow2z q11EdgeS002G009082E0LogK) = N3.frac (567591168090900807693968623322792446604321) (788653499131281261683755285112064200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (788653499131281261683755285112064200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((791314677265 : Int)-1) * 788653499131281261683755285112064200000000 < (567591168090900807693968623322792446604321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 713441445657043217105934351866197705220095 rfl
  have hInt18 : (567591168090900807693968623322792446604321 : Int) * 1099511627776 ≤ (791314677265 : Int) * 788653499131281261683755285112064200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75212053474238044577820933245866494779904 rfl
  have hBridge19 : (rup (q11EdgeS002G009082E0LogArgument / pow2z q11EdgeS002G009082E0LogK)) = N3.frac (791314677265) 1099511627776 := root129_rup_cert (791314677265 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G009082E0LogUp = N3.frac (791314677265) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (791314677265 : Int) * 1099511627776 = (791314677265 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G009082E0LogArgument / pow2z q11EdgeS002G009082E0LogK)) = q11EdgeS002G009082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G009082E0LogY_exact : logCoordinate q11EdgeS002G009082E0LogDown = q11EdgeS002G009082E0LogY := by
  have hBridge1 : q11EdgeS002G009082E0LogDown = N3.frac (49457167329) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((49457167329 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-19262309407 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS002G009082E0LogDown - (1 : Rat)) = N3.frac (-19262309407) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((49457167329 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (118176644065 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS002G009082E0LogDown + (1 : Rat)) = N3.frac (118176644065) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (118176644065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (118176644065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-19262309407 : Int) * 68719476736 * (118176644065 : Int) = (-19262309407 : Int) * 68719476736 * (118176644065 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G009082E0LogDown - (1 : Rat)) / (q11EdgeS002G009082E0LogDown + (1 : Rat))) = N3.frac (-19262309407) (118176644065) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G009082E0LogDown = ((q11EdgeS002G009082E0LogDown - (1 : Rat)) / (q11EdgeS002G009082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G009082E0LogDown = N3.frac (-19262309407) (118176644065) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G009082E0LogY = N3.frac (-19262309407) (118176644065) := rfl
  have hInt23 : (118176644065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (118176644065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-19262309407 : Int) * 118176644065 = (-19262309407 : Int) * 118176644065 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G009082E0LogDown = q11EdgeS002G009082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G009082E0LogH0 : Rat := ((33771329271959001682854488930567013374275130148067865341913067795075779814941285624535338436802244378158118159092 : Rat) / 33470105274599765193817821365658489757140224976714287032699101501669677751132508011762545997704828965805537109375)
def q11EdgeS002G009082E0LogH1 : Rat := ((811844510316497759538926887838183888900127230133763985161313562706508304792635872296279733 : Rat) / 2396590164056176461519014327388389693923163559234465381944319112279893241851703450712109375)
def q11EdgeS002G009082E0LogH2 : Rat := ((34986099937533253592006775124854732056610681987802653212501070220192 : Rat) / 171605209106098133832630309510410749018709138918714516954268815109375)
def q11EdgeS002G009082E0LogH3 : Rat := ((1792432825751068913260586412365118459102441133 : Rat) / 12287602709053508337868536773312724186266589375)
def q11EdgeS002G009082E0LogH4 : Rat := ((14269294572758336653756 : Rat) / 125691472822191297518025)
def q11EdgeS002G009082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G009082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G009082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G009082E0LogP1 : Rat := ((371036563691000691649 : Rat) / 13965719202465699724225)
def q11EdgeS002G009082E0LogP2 : Rat := ((137668131595626012797617480633396378339201 : Rat) / 195041312842119179966167250370043241051850625)
def q11EdgeS002G009082E0LogP3 : Rat := ((51079910477001555772425129429224259812634547246522572930032449 : Rat) / 2723892208033303711629052531911281730455700617757373284988393890625)
def q11EdgeS002G009082E0LogP4 : Rat := ((18952514457030601268430506744644333994761254509471396458095145760176253743013318401 : Rat) / 38041113715177404151095465514101423713066088241816910824513001782220527648439737312890625)
def q11EdgeS002G009082E0LogP5 : Rat := ((7032075837440646078757712794124969212081070095651507897293651583765454028354808139299623879509658733249 : Rat) / 531271512295234368155838434375531583446670237725623603693636531772534567478293777964484857106425856600087890625)
def q11EdgeS002G009082E0LogP6 : Rat := ((2609157254338493304961396395280254436365028394941466738734436029659539560454025549915843353276724740874373606838012192937601 : Rat) / 7419588760984546705208819493399894394610968700465538274231995940440646329474226931619651709001031722907796941883308608024824462890625)
theorem q11EdgeS002G009082E0LogH6_exact : hsum (q11EdgeS002G009082E0LogY ^ 2) 6 0 = q11EdgeS002G009082E0LogH6 := by
  have hBridge1 : q11EdgeS002G009082E0LogY = N3.frac (-19262309407) (118176644065) := rfl
  have hInt2 : (118176644065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (118176644065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13965719202465699724225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19262309407 : Int) * (-19262309407 : Int) * (13965719202465699724225 : Int) = (371036563691000691649 : Int) * 118176644065 * 118176644065 := rfl
  have hBridge6 : (q11EdgeS002G009082E0LogY * q11EdgeS002G009082E0LogY) = N3.frac (371036563691000691649) (13965719202465699724225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082E0LogY ^ 2) = (q11EdgeS002G009082E0LogY * q11EdgeS002G009082E0LogY) := pow_two q11EdgeS002G009082E0LogY
  have hBridge8 : (q11EdgeS002G009082E0LogY ^ 2) = N3.frac (371036563691000691649) (13965719202465699724225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G009082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G009082E0LogH5_exact : hsum (q11EdgeS002G009082E0LogY ^ 2) 5 1 = q11EdgeS002G009082E0LogH5 := by
  have hBridge1 : q11EdgeS002G009082E0LogY = N3.frac (-19262309407) (118176644065) := rfl
  have hInt2 : (118176644065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (118176644065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13965719202465699724225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19262309407 : Int) * (-19262309407 : Int) * (13965719202465699724225 : Int) = (371036563691000691649 : Int) * 118176644065 * 118176644065 := rfl
  have hBridge6 : (q11EdgeS002G009082E0LogY * q11EdgeS002G009082E0LogY) = N3.frac (371036563691000691649) (13965719202465699724225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082E0LogY ^ 2) = (q11EdgeS002G009082E0LogY * q11EdgeS002G009082E0LogY) := pow_two q11EdgeS002G009082E0LogY
  have hBridge8 : (q11EdgeS002G009082E0LogY ^ 2) = N3.frac (371036563691000691649) (13965719202465699724225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (13965719202465699724225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (371036563691000691649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 13965719202465699724225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G009082E0LogY ^ 2) * q11EdgeS002G009082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G009082E0LogY ^ 2) * q11EdgeS002G009082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G009082E0LogY ^ 2) * q11EdgeS002G009082E0LogH6)) = q11EdgeS002G009082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082E0LogY ^ 2) 5 0 q11EdgeS002G009082E0LogH6 q11EdgeS002G009082E0LogH5 q11EdgeS002G009082E0LogH6_exact hBridge32
theorem q11EdgeS002G009082E0LogH4_exact : hsum (q11EdgeS002G009082E0LogY ^ 2) 4 2 = q11EdgeS002G009082E0LogH4 := by
  have hBridge1 : q11EdgeS002G009082E0LogY = N3.frac (-19262309407) (118176644065) := rfl
  have hInt2 : (118176644065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (118176644065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13965719202465699724225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19262309407 : Int) * (-19262309407 : Int) * (13965719202465699724225 : Int) = (371036563691000691649 : Int) * 118176644065 * 118176644065 := rfl
  have hBridge6 : (q11EdgeS002G009082E0LogY * q11EdgeS002G009082E0LogY) = N3.frac (371036563691000691649) (13965719202465699724225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082E0LogY ^ 2) = (q11EdgeS002G009082E0LogY * q11EdgeS002G009082E0LogY) := pow_two q11EdgeS002G009082E0LogY
  have hBridge8 : (q11EdgeS002G009082E0LogY ^ 2) = N3.frac (371036563691000691649) (13965719202465699724225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082E0LogH4 = N3.frac (14269294572758336653756) (125691472822191297518025) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (13965719202465699724225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13965719202465699724225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (371036563691000691649 : Int) * (1 : Int) * (13965719202465699724225 : Int) = (33730596699181881059 : Int) * 13965719202465699724225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G009082E0LogY ^ 2) * q11EdgeS002G009082E0LogH5) = N3.frac (33730596699181881059) (13965719202465699724225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13965719202465699724225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (125691472822191297518025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13965719202465699724225 + (33730596699181881059 : Int) * 9) * (125691472822191297518025 : Int) = (14269294572758336653756 : Int) * 9 * 13965719202465699724225 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G009082E0LogY ^ 2) * q11EdgeS002G009082E0LogH5)) = N3.frac (14269294572758336653756) (125691472822191297518025) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (125691472822191297518025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (125691472822191297518025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14269294572758336653756 : Int) * 125691472822191297518025 = (14269294572758336653756 : Int) * 125691472822191297518025 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G009082E0LogY ^ 2) * q11EdgeS002G009082E0LogH5)) = q11EdgeS002G009082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082E0LogY ^ 2) 4 1 q11EdgeS002G009082E0LogH5 q11EdgeS002G009082E0LogH4 q11EdgeS002G009082E0LogH5_exact hBridge32
theorem q11EdgeS002G009082E0LogH3_exact : hsum (q11EdgeS002G009082E0LogY ^ 2) 3 3 = q11EdgeS002G009082E0LogH3 := by
  have hBridge1 : q11EdgeS002G009082E0LogY = N3.frac (-19262309407) (118176644065) := rfl
  have hInt2 : (118176644065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (118176644065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13965719202465699724225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19262309407 : Int) * (-19262309407 : Int) * (13965719202465699724225 : Int) = (371036563691000691649 : Int) * 118176644065 * 118176644065 := rfl
  have hBridge6 : (q11EdgeS002G009082E0LogY * q11EdgeS002G009082E0LogY) = N3.frac (371036563691000691649) (13965719202465699724225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082E0LogY ^ 2) = (q11EdgeS002G009082E0LogY * q11EdgeS002G009082E0LogY) := pow_two q11EdgeS002G009082E0LogY
  have hBridge8 : (q11EdgeS002G009082E0LogY ^ 2) = N3.frac (371036563691000691649) (13965719202465699724225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082E0LogH3 = N3.frac (1792432825751068913260586412365118459102441133) (12287602709053508337868536773312724186266589375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082E0LogH4 = N3.frac (14269294572758336653756) (125691472822191297518025) := rfl
  have hInt19 : (13965719202465699724225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (125691472822191297518025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1755371815579072619695505253330389169466655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (371036563691000691649 : Int) * (14269294572758336653756 : Int) * (1755371815579072619695505253330389169466655625 : Int) = (5294430024570899080725879862104184233683644 : Int) * 13965719202465699724225 * 125691472822191297518025 := rfl
  have hBridge23 : ((q11EdgeS002G009082E0LogY ^ 2) * q11EdgeS002G009082E0LogH4) = N3.frac (5294430024570899080725879862104184233683644) (1755371815579072619695505253330389169466655625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1755371815579072619695505253330389169466655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12287602709053508337868536773312724186266589375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1755371815579072619695505253330389169466655625 + (5294430024570899080725879862104184233683644 : Int) * 7) * (12287602709053508337868536773312724186266589375 : Int) = (1792432825751068913260586412365118459102441133 : Int) * 7 * 1755371815579072619695505253330389169466655625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G009082E0LogY ^ 2) * q11EdgeS002G009082E0LogH4)) = N3.frac (1792432825751068913260586412365118459102441133) (12287602709053508337868536773312724186266589375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12287602709053508337868536773312724186266589375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12287602709053508337868536773312724186266589375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1792432825751068913260586412365118459102441133 : Int) * 12287602709053508337868536773312724186266589375 = (1792432825751068913260586412365118459102441133 : Int) * 12287602709053508337868536773312724186266589375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G009082E0LogY ^ 2) * q11EdgeS002G009082E0LogH4)) = q11EdgeS002G009082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082E0LogY ^ 2) 3 2 q11EdgeS002G009082E0LogH4 q11EdgeS002G009082E0LogH3 q11EdgeS002G009082E0LogH4_exact hBridge32
theorem q11EdgeS002G009082E0LogH2_exact : hsum (q11EdgeS002G009082E0LogY ^ 2) 2 4 = q11EdgeS002G009082E0LogH2 := by
  have hBridge1 : q11EdgeS002G009082E0LogY = N3.frac (-19262309407) (118176644065) := rfl
  have hInt2 : (118176644065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (118176644065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13965719202465699724225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19262309407 : Int) * (-19262309407 : Int) * (13965719202465699724225 : Int) = (371036563691000691649 : Int) * 118176644065 * 118176644065 := rfl
  have hBridge6 : (q11EdgeS002G009082E0LogY * q11EdgeS002G009082E0LogY) = N3.frac (371036563691000691649) (13965719202465699724225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082E0LogY ^ 2) = (q11EdgeS002G009082E0LogY * q11EdgeS002G009082E0LogY) := pow_two q11EdgeS002G009082E0LogY
  have hBridge8 : (q11EdgeS002G009082E0LogY ^ 2) = N3.frac (371036563691000691649) (13965719202465699724225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082E0LogH2 = N3.frac (34986099937533253592006775124854732056610681987802653212501070220192) (171605209106098133832630309510410749018709138918714516954268815109375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082E0LogH3 = N3.frac (1792432825751068913260586412365118459102441133) (12287602709053508337868536773312724186266589375) := rfl
  have hInt19 : (13965719202465699724225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12287602709053508337868536773312724186266589375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (171605209106098133832630309510410749018709138918714516954268815109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (371036563691000691649 : Int) * (1792432825751068913260586412365118459102441133 : Int) * (171605209106098133832630309510410749018709138918714516954268815109375 : Int) = (665058116313626825480713222772582252868854204059749821647307198317 : Int) * 13965719202465699724225 * 12287602709053508337868536773312724186266589375 := rfl
  have hBridge23 : ((q11EdgeS002G009082E0LogY ^ 2) * q11EdgeS002G009082E0LogH3) = N3.frac (665058116313626825480713222772582252868854204059749821647307198317) (171605209106098133832630309510410749018709138918714516954268815109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (171605209106098133832630309510410749018709138918714516954268815109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (171605209106098133832630309510410749018709138918714516954268815109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 171605209106098133832630309510410749018709138918714516954268815109375 + (665058116313626825480713222772582252868854204059749821647307198317 : Int) * 5) * (171605209106098133832630309510410749018709138918714516954268815109375 : Int) = (34986099937533253592006775124854732056610681987802653212501070220192 : Int) * 5 * 171605209106098133832630309510410749018709138918714516954268815109375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G009082E0LogY ^ 2) * q11EdgeS002G009082E0LogH3)) = N3.frac (34986099937533253592006775124854732056610681987802653212501070220192) (171605209106098133832630309510410749018709138918714516954268815109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (171605209106098133832630309510410749018709138918714516954268815109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (171605209106098133832630309510410749018709138918714516954268815109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34986099937533253592006775124854732056610681987802653212501070220192 : Int) * 171605209106098133832630309510410749018709138918714516954268815109375 = (34986099937533253592006775124854732056610681987802653212501070220192 : Int) * 171605209106098133832630309510410749018709138918714516954268815109375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G009082E0LogY ^ 2) * q11EdgeS002G009082E0LogH3)) = q11EdgeS002G009082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082E0LogY ^ 2) 2 3 q11EdgeS002G009082E0LogH3 q11EdgeS002G009082E0LogH2 q11EdgeS002G009082E0LogH3_exact hBridge32
theorem q11EdgeS002G009082E0LogH1_exact : hsum (q11EdgeS002G009082E0LogY ^ 2) 1 5 = q11EdgeS002G009082E0LogH1 := by
  have hBridge1 : q11EdgeS002G009082E0LogY = N3.frac (-19262309407) (118176644065) := rfl
  have hInt2 : (118176644065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (118176644065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13965719202465699724225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19262309407 : Int) * (-19262309407 : Int) * (13965719202465699724225 : Int) = (371036563691000691649 : Int) * 118176644065 * 118176644065 := rfl
  have hBridge6 : (q11EdgeS002G009082E0LogY * q11EdgeS002G009082E0LogY) = N3.frac (371036563691000691649) (13965719202465699724225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082E0LogY ^ 2) = (q11EdgeS002G009082E0LogY * q11EdgeS002G009082E0LogY) := pow_two q11EdgeS002G009082E0LogY
  have hBridge8 : (q11EdgeS002G009082E0LogY ^ 2) = N3.frac (371036563691000691649) (13965719202465699724225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082E0LogH1 = N3.frac (811844510316497759538926887838183888900127230133763985161313562706508304792635872296279733) (2396590164056176461519014327388389693923163559234465381944319112279893241851703450712109375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082E0LogH2 = N3.frac (34986099937533253592006775124854732056610681987802653212501070220192) (171605209106098133832630309510410749018709138918714516954268815109375) := rfl
  have hInt19 : (13965719202465699724225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (171605209106098133832630309510410749018709138918714516954268815109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2396590164056176461519014327388389693923163559234465381944319112279893241851703450712109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (371036563691000691649 : Int) * (34986099937533253592006775124854732056610681987802653212501070220192 : Int) * (2396590164056176461519014327388389693923163559234465381944319112279893241851703450712109375 : Int) = (12981122297772272365922112042053990925739377055608857846540525279877224175401388725576608 : Int) * 13965719202465699724225 * 171605209106098133832630309510410749018709138918714516954268815109375 := rfl
  have hBridge23 : ((q11EdgeS002G009082E0LogY ^ 2) * q11EdgeS002G009082E0LogH2) = N3.frac (12981122297772272365922112042053990925739377055608857846540525279877224175401388725576608) (2396590164056176461519014327388389693923163559234465381944319112279893241851703450712109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2396590164056176461519014327388389693923163559234465381944319112279893241851703450712109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2396590164056176461519014327388389693923163559234465381944319112279893241851703450712109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2396590164056176461519014327388389693923163559234465381944319112279893241851703450712109375 + (12981122297772272365922112042053990925739377055608857846540525279877224175401388725576608 : Int) * 3) * (2396590164056176461519014327388389693923163559234465381944319112279893241851703450712109375 : Int) = (811844510316497759538926887838183888900127230133763985161313562706508304792635872296279733 : Int) * 3 * 2396590164056176461519014327388389693923163559234465381944319112279893241851703450712109375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G009082E0LogY ^ 2) * q11EdgeS002G009082E0LogH2)) = N3.frac (811844510316497759538926887838183888900127230133763985161313562706508304792635872296279733) (2396590164056176461519014327388389693923163559234465381944319112279893241851703450712109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2396590164056176461519014327388389693923163559234465381944319112279893241851703450712109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2396590164056176461519014327388389693923163559234465381944319112279893241851703450712109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (811844510316497759538926887838183888900127230133763985161313562706508304792635872296279733 : Int) * 2396590164056176461519014327388389693923163559234465381944319112279893241851703450712109375 = (811844510316497759538926887838183888900127230133763985161313562706508304792635872296279733 : Int) * 2396590164056176461519014327388389693923163559234465381944319112279893241851703450712109375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G009082E0LogY ^ 2) * q11EdgeS002G009082E0LogH2)) = q11EdgeS002G009082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082E0LogY ^ 2) 1 4 q11EdgeS002G009082E0LogH2 q11EdgeS002G009082E0LogH1 q11EdgeS002G009082E0LogH2_exact hBridge32
theorem q11EdgeS002G009082E0LogH0_exact : hsum (q11EdgeS002G009082E0LogY ^ 2) 0 6 = q11EdgeS002G009082E0LogH0 := by
  have hBridge1 : q11EdgeS002G009082E0LogY = N3.frac (-19262309407) (118176644065) := rfl
  have hInt2 : (118176644065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (118176644065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13965719202465699724225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19262309407 : Int) * (-19262309407 : Int) * (13965719202465699724225 : Int) = (371036563691000691649 : Int) * 118176644065 * 118176644065 := rfl
  have hBridge6 : (q11EdgeS002G009082E0LogY * q11EdgeS002G009082E0LogY) = N3.frac (371036563691000691649) (13965719202465699724225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082E0LogY ^ 2) = (q11EdgeS002G009082E0LogY * q11EdgeS002G009082E0LogY) := pow_two q11EdgeS002G009082E0LogY
  have hBridge8 : (q11EdgeS002G009082E0LogY ^ 2) = N3.frac (371036563691000691649) (13965719202465699724225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082E0LogH0 = N3.frac (33771329271959001682854488930567013374275130148067865341913067795075779814941285624535338436802244378158118159092) (33470105274599765193817821365658489757140224976714287032699101501669677751132508011762545997704828965805537109375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082E0LogH1 = N3.frac (811844510316497759538926887838183888900127230133763985161313562706508304792635872296279733) (2396590164056176461519014327388389693923163559234465381944319112279893241851703450712109375) := rfl
  have hInt19 : (13965719202465699724225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2396590164056176461519014327388389693923163559234465381944319112279893241851703450712109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33470105274599765193817821365658489757140224976714287032699101501669677751132508011762545997704828965805537109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (371036563691000691649 : Int) * (811844510316497759538926887838183888900127230133763985161313562706508304792635872296279733 : Int) * (33470105274599765193817821365658489757140224976714287032699101501669677751132508011762545997704828965805537109375 : Int) = (301223997359236489036667564908523617134905171353578309213966293406102063808777612772792439097415412352581049717 : Int) * 13965719202465699724225 * 2396590164056176461519014327388389693923163559234465381944319112279893241851703450712109375 := rfl
  have hBridge23 : ((q11EdgeS002G009082E0LogY ^ 2) * q11EdgeS002G009082E0LogH1) = N3.frac (301223997359236489036667564908523617134905171353578309213966293406102063808777612772792439097415412352581049717) (33470105274599765193817821365658489757140224976714287032699101501669677751132508011762545997704828965805537109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33470105274599765193817821365658489757140224976714287032699101501669677751132508011762545997704828965805537109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33470105274599765193817821365658489757140224976714287032699101501669677751132508011762545997704828965805537109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33470105274599765193817821365658489757140224976714287032699101501669677751132508011762545997704828965805537109375 + (301223997359236489036667564908523617134905171353578309213966293406102063808777612772792439097415412352581049717 : Int) * 1) * (33470105274599765193817821365658489757140224976714287032699101501669677751132508011762545997704828965805537109375 : Int) = (33771329271959001682854488930567013374275130148067865341913067795075779814941285624535338436802244378158118159092 : Int) * 1 * 33470105274599765193817821365658489757140224976714287032699101501669677751132508011762545997704828965805537109375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G009082E0LogY ^ 2) * q11EdgeS002G009082E0LogH1)) = N3.frac (33771329271959001682854488930567013374275130148067865341913067795075779814941285624535338436802244378158118159092) (33470105274599765193817821365658489757140224976714287032699101501669677751132508011762545997704828965805537109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33470105274599765193817821365658489757140224976714287032699101501669677751132508011762545997704828965805537109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33470105274599765193817821365658489757140224976714287032699101501669677751132508011762545997704828965805537109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33771329271959001682854488930567013374275130148067865341913067795075779814941285624535338436802244378158118159092 : Int) * 33470105274599765193817821365658489757140224976714287032699101501669677751132508011762545997704828965805537109375 = (33771329271959001682854488930567013374275130148067865341913067795075779814941285624535338436802244378158118159092 : Int) * 33470105274599765193817821365658489757140224976714287032699101501669677751132508011762545997704828965805537109375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G009082E0LogY ^ 2) * q11EdgeS002G009082E0LogH1)) = q11EdgeS002G009082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082E0LogY ^ 2) 0 5 q11EdgeS002G009082E0LogH1 q11EdgeS002G009082E0LogH0 q11EdgeS002G009082E0LogH1_exact hBridge32
theorem q11EdgeS002G009082E0LogP0_exact : (q11EdgeS002G009082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G009082E0LogP0 := by
  have hBridge1 : q11EdgeS002G009082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G009082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G009082E0LogP1_exact : (q11EdgeS002G009082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G009082E0LogP1 := by
  have hBridge1 : q11EdgeS002G009082E0LogP1 = N3.frac (371036563691000691649) (13965719202465699724225) := rfl
  have hBridge2 : q11EdgeS002G009082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G009082E0LogY = N3.frac (-19262309407) (118176644065) := rfl
  have hInt4 : (118176644065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (118176644065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13965719202465699724225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19262309407 : Int) * (-19262309407 : Int) * (13965719202465699724225 : Int) = (371036563691000691649 : Int) * 118176644065 * 118176644065 := rfl
  have hBridge8 : (q11EdgeS002G009082E0LogY * q11EdgeS002G009082E0LogY) = N3.frac (371036563691000691649) (13965719202465699724225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082E0LogY ^ 2) = (q11EdgeS002G009082E0LogY * q11EdgeS002G009082E0LogY) := pow_two q11EdgeS002G009082E0LogY
  have hBridge10 : (q11EdgeS002G009082E0LogY ^ 2) = N3.frac (371036563691000691649) (13965719202465699724225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13965719202465699724225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13965719202465699724225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (371036563691000691649 : Int) * (13965719202465699724225 : Int) = (371036563691000691649 : Int) * 1 * 13965719202465699724225 := rfl
  have hBridge15 : (q11EdgeS002G009082E0LogP0 * (q11EdgeS002G009082E0LogY ^ 2)) = N3.frac (371036563691000691649) (13965719202465699724225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13965719202465699724225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13965719202465699724225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (371036563691000691649 : Int) * 13965719202465699724225 = (371036563691000691649 : Int) * 13965719202465699724225 := rfl
  have hBridge19 : (q11EdgeS002G009082E0LogP0 * (q11EdgeS002G009082E0LogY ^ 2)) = q11EdgeS002G009082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082E0LogY ^ 2) 0 q11EdgeS002G009082E0LogP0 q11EdgeS002G009082E0LogP1 q11EdgeS002G009082E0LogP0_exact hBridge19
theorem q11EdgeS002G009082E0LogP2_exact : (q11EdgeS002G009082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G009082E0LogP2 := by
  have hBridge1 : q11EdgeS002G009082E0LogP2 = N3.frac (137668131595626012797617480633396378339201) (195041312842119179966167250370043241051850625) := rfl
  have hBridge2 : q11EdgeS002G009082E0LogP1 = N3.frac (371036563691000691649) (13965719202465699724225) := rfl
  have hBridge3 : q11EdgeS002G009082E0LogY = N3.frac (-19262309407) (118176644065) := rfl
  have hInt4 : (118176644065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (118176644065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13965719202465699724225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19262309407 : Int) * (-19262309407 : Int) * (13965719202465699724225 : Int) = (371036563691000691649 : Int) * 118176644065 * 118176644065 := rfl
  have hBridge8 : (q11EdgeS002G009082E0LogY * q11EdgeS002G009082E0LogY) = N3.frac (371036563691000691649) (13965719202465699724225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082E0LogY ^ 2) = (q11EdgeS002G009082E0LogY * q11EdgeS002G009082E0LogY) := pow_two q11EdgeS002G009082E0LogY
  have hBridge10 : (q11EdgeS002G009082E0LogY ^ 2) = N3.frac (371036563691000691649) (13965719202465699724225) := hBridge9.trans hBridge8
  have hInt11 : (13965719202465699724225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13965719202465699724225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (195041312842119179966167250370043241051850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (371036563691000691649 : Int) * (371036563691000691649 : Int) * (195041312842119179966167250370043241051850625 : Int) = (137668131595626012797617480633396378339201 : Int) * 13965719202465699724225 * 13965719202465699724225 := rfl
  have hBridge15 : (q11EdgeS002G009082E0LogP1 * (q11EdgeS002G009082E0LogY ^ 2)) = N3.frac (137668131595626012797617480633396378339201) (195041312842119179966167250370043241051850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (195041312842119179966167250370043241051850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (195041312842119179966167250370043241051850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137668131595626012797617480633396378339201 : Int) * 195041312842119179966167250370043241051850625 = (137668131595626012797617480633396378339201 : Int) * 195041312842119179966167250370043241051850625 := rfl
  have hBridge19 : (q11EdgeS002G009082E0LogP1 * (q11EdgeS002G009082E0LogY ^ 2)) = q11EdgeS002G009082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082E0LogY ^ 2) 1 q11EdgeS002G009082E0LogP1 q11EdgeS002G009082E0LogP2 q11EdgeS002G009082E0LogP1_exact hBridge19
theorem q11EdgeS002G009082E0LogP3_exact : (q11EdgeS002G009082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G009082E0LogP3 := by
  have hBridge1 : q11EdgeS002G009082E0LogP3 = N3.frac (51079910477001555772425129429224259812634547246522572930032449) (2723892208033303711629052531911281730455700617757373284988393890625) := rfl
  have hBridge2 : q11EdgeS002G009082E0LogP2 = N3.frac (137668131595626012797617480633396378339201) (195041312842119179966167250370043241051850625) := rfl
  have hBridge3 : q11EdgeS002G009082E0LogY = N3.frac (-19262309407) (118176644065) := rfl
  have hInt4 : (118176644065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (118176644065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13965719202465699724225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19262309407 : Int) * (-19262309407 : Int) * (13965719202465699724225 : Int) = (371036563691000691649 : Int) * 118176644065 * 118176644065 := rfl
  have hBridge8 : (q11EdgeS002G009082E0LogY * q11EdgeS002G009082E0LogY) = N3.frac (371036563691000691649) (13965719202465699724225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082E0LogY ^ 2) = (q11EdgeS002G009082E0LogY * q11EdgeS002G009082E0LogY) := pow_two q11EdgeS002G009082E0LogY
  have hBridge10 : (q11EdgeS002G009082E0LogY ^ 2) = N3.frac (371036563691000691649) (13965719202465699724225) := hBridge9.trans hBridge8
  have hInt11 : (195041312842119179966167250370043241051850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13965719202465699724225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2723892208033303711629052531911281730455700617757373284988393890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137668131595626012797617480633396378339201 : Int) * (371036563691000691649 : Int) * (2723892208033303711629052531911281730455700617757373284988393890625 : Int) = (51079910477001555772425129429224259812634547246522572930032449 : Int) * 195041312842119179966167250370043241051850625 * 13965719202465699724225 := rfl
  have hBridge15 : (q11EdgeS002G009082E0LogP2 * (q11EdgeS002G009082E0LogY ^ 2)) = N3.frac (51079910477001555772425129429224259812634547246522572930032449) (2723892208033303711629052531911281730455700617757373284988393890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2723892208033303711629052531911281730455700617757373284988393890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2723892208033303711629052531911281730455700617757373284988393890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51079910477001555772425129429224259812634547246522572930032449 : Int) * 2723892208033303711629052531911281730455700617757373284988393890625 = (51079910477001555772425129429224259812634547246522572930032449 : Int) * 2723892208033303711629052531911281730455700617757373284988393890625 := rfl
  have hBridge19 : (q11EdgeS002G009082E0LogP2 * (q11EdgeS002G009082E0LogY ^ 2)) = q11EdgeS002G009082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082E0LogY ^ 2) 2 q11EdgeS002G009082E0LogP2 q11EdgeS002G009082E0LogP3 q11EdgeS002G009082E0LogP2_exact hBridge19
theorem q11EdgeS002G009082E0LogP4_exact : (q11EdgeS002G009082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G009082E0LogP4 := by
  have hBridge1 : q11EdgeS002G009082E0LogP4 = N3.frac (18952514457030601268430506744644333994761254509471396458095145760176253743013318401) (38041113715177404151095465514101423713066088241816910824513001782220527648439737312890625) := rfl
  have hBridge2 : q11EdgeS002G009082E0LogP3 = N3.frac (51079910477001555772425129429224259812634547246522572930032449) (2723892208033303711629052531911281730455700617757373284988393890625) := rfl
  have hBridge3 : q11EdgeS002G009082E0LogY = N3.frac (-19262309407) (118176644065) := rfl
  have hInt4 : (118176644065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (118176644065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13965719202465699724225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19262309407 : Int) * (-19262309407 : Int) * (13965719202465699724225 : Int) = (371036563691000691649 : Int) * 118176644065 * 118176644065 := rfl
  have hBridge8 : (q11EdgeS002G009082E0LogY * q11EdgeS002G009082E0LogY) = N3.frac (371036563691000691649) (13965719202465699724225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082E0LogY ^ 2) = (q11EdgeS002G009082E0LogY * q11EdgeS002G009082E0LogY) := pow_two q11EdgeS002G009082E0LogY
  have hBridge10 : (q11EdgeS002G009082E0LogY ^ 2) = N3.frac (371036563691000691649) (13965719202465699724225) := hBridge9.trans hBridge8
  have hInt11 : (2723892208033303711629052531911281730455700617757373284988393890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13965719202465699724225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38041113715177404151095465514101423713066088241816910824513001782220527648439737312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51079910477001555772425129429224259812634547246522572930032449 : Int) * (371036563691000691649 : Int) * (38041113715177404151095465514101423713066088241816910824513001782220527648439737312890625 : Int) = (18952514457030601268430506744644333994761254509471396458095145760176253743013318401 : Int) * 2723892208033303711629052531911281730455700617757373284988393890625 * 13965719202465699724225 := rfl
  have hBridge15 : (q11EdgeS002G009082E0LogP3 * (q11EdgeS002G009082E0LogY ^ 2)) = N3.frac (18952514457030601268430506744644333994761254509471396458095145760176253743013318401) (38041113715177404151095465514101423713066088241816910824513001782220527648439737312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38041113715177404151095465514101423713066088241816910824513001782220527648439737312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38041113715177404151095465514101423713066088241816910824513001782220527648439737312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18952514457030601268430506744644333994761254509471396458095145760176253743013318401 : Int) * 38041113715177404151095465514101423713066088241816910824513001782220527648439737312890625 = (18952514457030601268430506744644333994761254509471396458095145760176253743013318401 : Int) * 38041113715177404151095465514101423713066088241816910824513001782220527648439737312890625 := rfl
  have hBridge19 : (q11EdgeS002G009082E0LogP3 * (q11EdgeS002G009082E0LogY ^ 2)) = q11EdgeS002G009082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082E0LogY ^ 2) 3 q11EdgeS002G009082E0LogP3 q11EdgeS002G009082E0LogP4 q11EdgeS002G009082E0LogP3_exact hBridge19
theorem q11EdgeS002G009082E0LogP5_exact : (q11EdgeS002G009082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G009082E0LogP5 := by
  have hBridge1 : q11EdgeS002G009082E0LogP5 = N3.frac (7032075837440646078757712794124969212081070095651507897293651583765454028354808139299623879509658733249) (531271512295234368155838434375531583446670237725623603693636531772534567478293777964484857106425856600087890625) := rfl
  have hBridge2 : q11EdgeS002G009082E0LogP4 = N3.frac (18952514457030601268430506744644333994761254509471396458095145760176253743013318401) (38041113715177404151095465514101423713066088241816910824513001782220527648439737312890625) := rfl
  have hBridge3 : q11EdgeS002G009082E0LogY = N3.frac (-19262309407) (118176644065) := rfl
  have hInt4 : (118176644065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (118176644065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13965719202465699724225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19262309407 : Int) * (-19262309407 : Int) * (13965719202465699724225 : Int) = (371036563691000691649 : Int) * 118176644065 * 118176644065 := rfl
  have hBridge8 : (q11EdgeS002G009082E0LogY * q11EdgeS002G009082E0LogY) = N3.frac (371036563691000691649) (13965719202465699724225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082E0LogY ^ 2) = (q11EdgeS002G009082E0LogY * q11EdgeS002G009082E0LogY) := pow_two q11EdgeS002G009082E0LogY
  have hBridge10 : (q11EdgeS002G009082E0LogY ^ 2) = N3.frac (371036563691000691649) (13965719202465699724225) := hBridge9.trans hBridge8
  have hInt11 : (38041113715177404151095465514101423713066088241816910824513001782220527648439737312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13965719202465699724225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (531271512295234368155838434375531583446670237725623603693636531772534567478293777964484857106425856600087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18952514457030601268430506744644333994761254509471396458095145760176253743013318401 : Int) * (371036563691000691649 : Int) * (531271512295234368155838434375531583446670237725623603693636531772534567478293777964484857106425856600087890625 : Int) = (7032075837440646078757712794124969212081070095651507897293651583765454028354808139299623879509658733249 : Int) * 38041113715177404151095465514101423713066088241816910824513001782220527648439737312890625 * 13965719202465699724225 := rfl
  have hBridge15 : (q11EdgeS002G009082E0LogP4 * (q11EdgeS002G009082E0LogY ^ 2)) = N3.frac (7032075837440646078757712794124969212081070095651507897293651583765454028354808139299623879509658733249) (531271512295234368155838434375531583446670237725623603693636531772534567478293777964484857106425856600087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (531271512295234368155838434375531583446670237725623603693636531772534567478293777964484857106425856600087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (531271512295234368155838434375531583446670237725623603693636531772534567478293777964484857106425856600087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7032075837440646078757712794124969212081070095651507897293651583765454028354808139299623879509658733249 : Int) * 531271512295234368155838434375531583446670237725623603693636531772534567478293777964484857106425856600087890625 = (7032075837440646078757712794124969212081070095651507897293651583765454028354808139299623879509658733249 : Int) * 531271512295234368155838434375531583446670237725623603693636531772534567478293777964484857106425856600087890625 := rfl
  have hBridge19 : (q11EdgeS002G009082E0LogP4 * (q11EdgeS002G009082E0LogY ^ 2)) = q11EdgeS002G009082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082E0LogY ^ 2) 4 q11EdgeS002G009082E0LogP4 q11EdgeS002G009082E0LogP5 q11EdgeS002G009082E0LogP4_exact hBridge19
theorem q11EdgeS002G009082E0LogP6_exact : (q11EdgeS002G009082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G009082E0LogP6 := by
  have hBridge1 : q11EdgeS002G009082E0LogP6 = N3.frac (2609157254338493304961396395280254436365028394941466738734436029659539560454025549915843353276724740874373606838012192937601) (7419588760984546705208819493399894394610968700465538274231995940440646329474226931619651709001031722907796941883308608024824462890625) := rfl
  have hBridge2 : q11EdgeS002G009082E0LogP5 = N3.frac (7032075837440646078757712794124969212081070095651507897293651583765454028354808139299623879509658733249) (531271512295234368155838434375531583446670237725623603693636531772534567478293777964484857106425856600087890625) := rfl
  have hBridge3 : q11EdgeS002G009082E0LogY = N3.frac (-19262309407) (118176644065) := rfl
  have hInt4 : (118176644065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (118176644065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13965719202465699724225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19262309407 : Int) * (-19262309407 : Int) * (13965719202465699724225 : Int) = (371036563691000691649 : Int) * 118176644065 * 118176644065 := rfl
  have hBridge8 : (q11EdgeS002G009082E0LogY * q11EdgeS002G009082E0LogY) = N3.frac (371036563691000691649) (13965719202465699724225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082E0LogY ^ 2) = (q11EdgeS002G009082E0LogY * q11EdgeS002G009082E0LogY) := pow_two q11EdgeS002G009082E0LogY
  have hBridge10 : (q11EdgeS002G009082E0LogY ^ 2) = N3.frac (371036563691000691649) (13965719202465699724225) := hBridge9.trans hBridge8
  have hInt11 : (531271512295234368155838434375531583446670237725623603693636531772534567478293777964484857106425856600087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13965719202465699724225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7419588760984546705208819493399894394610968700465538274231995940440646329474226931619651709001031722907796941883308608024824462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7032075837440646078757712794124969212081070095651507897293651583765454028354808139299623879509658733249 : Int) * (371036563691000691649 : Int) * (7419588760984546705208819493399894394610968700465538274231995940440646329474226931619651709001031722907796941883308608024824462890625 : Int) = (2609157254338493304961396395280254436365028394941466738734436029659539560454025549915843353276724740874373606838012192937601 : Int) * 531271512295234368155838434375531583446670237725623603693636531772534567478293777964484857106425856600087890625 * 13965719202465699724225 := rfl
  have hBridge15 : (q11EdgeS002G009082E0LogP5 * (q11EdgeS002G009082E0LogY ^ 2)) = N3.frac (2609157254338493304961396395280254436365028394941466738734436029659539560454025549915843353276724740874373606838012192937601) (7419588760984546705208819493399894394610968700465538274231995940440646329474226931619651709001031722907796941883308608024824462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7419588760984546705208819493399894394610968700465538274231995940440646329474226931619651709001031722907796941883308608024824462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7419588760984546705208819493399894394610968700465538274231995940440646329474226931619651709001031722907796941883308608024824462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2609157254338493304961396395280254436365028394941466738734436029659539560454025549915843353276724740874373606838012192937601 : Int) * 7419588760984546705208819493399894394610968700465538274231995940440646329474226931619651709001031722907796941883308608024824462890625 = (2609157254338493304961396395280254436365028394941466738734436029659539560454025549915843353276724740874373606838012192937601 : Int) * 7419588760984546705208819493399894394610968700465538274231995940440646329474226931619651709001031722907796941883308608024824462890625 := rfl
  have hBridge19 : (q11EdgeS002G009082E0LogP5 * (q11EdgeS002G009082E0LogY ^ 2)) = q11EdgeS002G009082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082E0LogY ^ 2) 5 q11EdgeS002G009082E0LogP5 q11EdgeS002G009082E0LogP6 q11EdgeS002G009082E0LogP5_exact hBridge19
def q11EdgeS002G009082E0LogPositive : QI := ⟨((962356275107 : Rat) / 549755813888), ((1924712550475 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G009082E0LogPositive_exact : logPos q11EdgeS002G009082E0LogArgument q11EdgeS002G009082E0LogK = q11EdgeS002G009082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G009082E0LogArgument q11EdgeS002G009082E0LogK q11EdgeS002G009082E0LogDown q11EdgeS002G009082E0LogUp q11EdgeS002G009082E0LogY q11EdgeS002G009082E0LogH0 q11EdgeS002G009082E0LogP6 q11EdgeS002G009082E0LogPositive
    q11EdgeS002G009082E0LogDown_exact q11EdgeS002G009082E0LogUp_exact q11EdgeS002G009082E0LogY_exact q11EdgeS002G009082E0LogH0_exact q11EdgeS002G009082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082E0LogDown = N3.frac (49457167329) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G009082E0LogUp = N3.frac (791314677265) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G009082E0LogY = N3.frac (-19262309407) (118176644065) := rfl
  have hBridge7 : q11EdgeS002G009082E0LogH0 = N3.frac (33771329271959001682854488930567013374275130148067865341913067795075779814941285624535338436802244378158118159092) (33470105274599765193817821365658489757140224976714287032699101501669677751132508011762545997704828965805537109375) := rfl
  have hBridge8 : q11EdgeS002G009082E0LogP6 = N3.frac (2609157254338493304961396395280254436365028394941466738734436029659539560454025549915843353276724740874373606838012192937601) (7419588760984546705208819493399894394610968700465538274231995940440646329474226931619651709001031722907796941883308608024824462890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (49457167329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49457167328 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G009082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (118176644065 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118176644064 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-19262309407 : Int) * 1 < (0 : Int) * 118176644065 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19262309406 rfl
  have hBridge16 : q11EdgeS002G009082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G009082E0LogY) = N3.frac (19262309407) (118176644065) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-19262309407) (118176644065))
  have hInt18 : (118176644065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33470105274599765193817821365658489757140224976714287032699101501669677751132508011762545997704828965805537109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3955384717854455536642384413983175558375008659367187211863526734408124510798836049956823231668953879623703014980758349609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-19262309407 : Int) * (33771329271959001682854488930567013374275130148067865341913067795075779814941285624535338436802244378158118159092 : Int) * (3955384717854455536642384413983175558375008659367187211863526734408124510798836049956823231668953879623703014980758349609375 : Int) = (-650513793522150339433976852739438351563194651257276945449941357165316941807204245238160919575144546884107984749295354178444 : Int) * 118176644065 * 33470105274599765193817821365658489757140224976714287032699101501669677751132508011762545997704828965805537109375 := rfl
  have hBridge22 : (q11EdgeS002G009082E0LogY * q11EdgeS002G009082E0LogH0) = N3.frac (-650513793522150339433976852739438351563194651257276945449941357165316941807204245238160919575144546884107984749295354178444) (3955384717854455536642384413983175558375008659367187211863526734408124510798836049956823231668953879623703014980758349609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3955384717854455536642384413983175558375008659367187211863526734408124510798836049956823231668953879623703014980758349609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3955384717854455536642384413983175558375008659367187211863526734408124510798836049956823231668953879623703014980758349609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-650513793522150339433976852739438351563194651257276945449941357165316941807204245238160919575144546884107984749295354178444 : Int) * (3955384717854455536642384413983175558375008659367187211863526734408124510798836049956823231668953879623703014980758349609375 : Int) = (-1301027587044300678867953705478876703126389302514553890899882714330633883614408490476321839150289093768215969498590708356888 : Int) * 1 * 3955384717854455536642384413983175558375008659367187211863526734408124510798836049956823231668953879623703014980758349609375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G009082E0LogY * q11EdgeS002G009082E0LogH0)) = N3.frac (-1301027587044300678867953705478876703126389302514553890899882714330633883614408490476321839150289093768215969498590708356888) (3955384717854455536642384413983175558375008659367187211863526734408124510798836049956823231668953879623703014980758349609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (118176644065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7419588760984546705208819493399894394610968700465538274231995940440646329474226931619651709001031722907796941883308608024824462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (876822100115545134946831142770352936580529102259771516432548945487979200536824434689052673973883882635848426014239252135100283235130191650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19262309407 : Int) * (2609157254338493304961396395280254436365028394941466738734436029659539560454025549915843353276724740874373606838012192937601 : Int) * (876822100115545134946831142770352936580529102259771516432548945487979200536824434689052673973883882635848426014239252135100283235130191650390625 : Int) = (50258394324586651150364425556662735430947569337703125975901938408950679882622221541162297482160679250294084132228361789202650706312607 : Int) * 118176644065 * 7419588760984546705208819493399894394610968700465538274231995940440646329474226931619651709001031722907796941883308608024824462890625 := rfl
  have hBridge32 : ((-q11EdgeS002G009082E0LogY) * q11EdgeS002G009082E0LogP6) = N3.frac (50258394324586651150364425556662735430947569337703125975901938408950679882622221541162297482160679250294084132228361789202650706312607) (876822100115545134946831142770352936580529102259771516432548945487979200536824434689052673973883882635848426014239252135100283235130191650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (118176644065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (118176644065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (13965719202465699724225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-19262309407 : Int) * (-19262309407 : Int) * (13965719202465699724225 : Int) = (371036563691000691649 : Int) * 118176644065 * 118176644065 := rfl
  have hBridge37 : (q11EdgeS002G009082E0LogY * q11EdgeS002G009082E0LogY) = N3.frac (371036563691000691649) (13965719202465699724225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G009082E0LogY ^ 2) = (q11EdgeS002G009082E0LogY * q11EdgeS002G009082E0LogY) := pow_two q11EdgeS002G009082E0LogY
  have hBridge39 : (q11EdgeS002G009082E0LogY ^ 2) = N3.frac (371036563691000691649) (13965719202465699724225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (13965719202465699724225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (13965719202465699724225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 13965719202465699724225 - (371036563691000691649 : Int) * 1) * (13965719202465699724225 : Int) = (13594682638774699032576 : Int) * 1 * 13965719202465699724225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G009082E0LogY ^ 2)) = N3.frac (13594682638774699032576) (13965719202465699724225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (876822100115545134946831142770352936580529102259771516432548945487979200536824434689052673973883882635848426014239252135100283235130191650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (13965719202465699724225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (853526983388741714433697422639792750989481785816067363159430113890411434990232801736935507778624813255353616626438319430673528940134400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (13594682638774699032576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (50258394324586651150364425556662735430947569337703125975901938408950679882622221541162297482160679250294084132228361789202650706312607 : Int) * 13965719202465699724225 * (853526983388741714433697422639792750989481785816067363159430113890411434990232801736935507778624813255353616626438319430673528940134400000000000 : Int) = (50258394324586651150364425556662735430947569337703125975901938408950679882622221541162297482160679250294084132228361789202650706312607 : Int) * 876822100115545134946831142770352936580529102259771516432548945487979200536824434689052673973883882635848426014239252135100283235130191650390625 * (13594682638774699032576 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G009082E0LogY) * q11EdgeS002G009082E0LogP6) / ((1 : Rat) - (q11EdgeS002G009082E0LogY ^ 2))) = N3.frac (50258394324586651150364425556662735430947569337703125975901938408950679882622221541162297482160679250294084132228361789202650706312607) (853526983388741714433697422639792750989481785816067363159430113890411434990232801736935507778624813255353616626438319430673528940134400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (853526983388741714433697422639792750989481785816067363159430113890411434990232801736935507778624813255353616626438319430673528940134400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (426763491694370857216848711319896375494740892908033681579715056945205717495116400868467753889312406627676808313219159715336764470067200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (50258394324586651150364425556662735430947569337703125975901938408950679882622221541162297482160679250294084132228361789202650706312607 : Int) * (426763491694370857216848711319896375494740892908033681579715056945205717495116400868467753889312406627676808313219159715336764470067200000000000 : Int) = (50258394324586651150364425556662735430947569337703125975901938408950679882622221541162297482160679250294084132228361789202650706312607 : Int) * 1 * 853526983388741714433697422639792750989481785816067363159430113890411434990232801736935507778624813255353616626438319430673528940134400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G009082E0LogY) * q11EdgeS002G009082E0LogP6) / ((1 : Rat) - (q11EdgeS002G009082E0LogY ^ 2)))) = N3.frac (50258394324586651150364425556662735430947569337703125975901938408950679882622221541162297482160679250294084132228361789202650706312607) (426763491694370857216848711319896375494740892908033681579715056945205717495116400868467753889312406627676808313219159715336764470067200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS002G009082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G009082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G009082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G009082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((791314677265 : Int) * 68719476736 - (49457167329 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS002G009082E0LogUp - q11EdgeS002G009082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (791314677264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (49457167329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (791314677264 : Int) = (1 : Int) * 1099511627776 * (49457167329 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G009082E0LogUp - q11EdgeS002G009082E0LogDown) / q11EdgeS002G009082E0LogDown) = N3.frac (1) (791314677264) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3955384717854455536642384413983175558375008659367187211863526734408124510798836049956823231668953879623703014980758349609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (426763491694370857216848711319896375494740892908033681579715056945205717495116400868467753889312406627676808313219159715336764470067200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1792406665116357600310764587543564777077911750213741462634803239169864013479488883647564566335112107836242594915520470804414410774282240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1301027587044300678867953705478876703126389302514553890899882714330633883614408490476321839150289093768215969498590708356888 : Int) * 426763491694370857216848711319896375494740892908033681579715056945205717495116400868467753889312406627676808313219159715336764470067200000000000 - (50258394324586651150364425556662735430947569337703125975901938408950679882622221541162297482160679250294084132228361789202650706312607 : Int) * 3955384717854455536642384413983175558375008659367187211863526734408124510798836049956823231668953879623703014980758349609375) * (1792406665116357600310764587543564777077911750213741462634803239169864013479488883647564566335112107836242594915520470804414410774282240000000000 : Int) = (-589568571883021689126453638219361066478591661584604246893218530305032742583296816612185626892320011223610508837561464365875751076984722704712399 : Int) * 3955384717854455536642384413983175558375008659367187211863526734408124510798836049956823231668953879623703014980758349609375 * 426763491694370857216848711319896375494740892908033681579715056945205717495116400868467753889312406627676808313219159715336764470067200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G009082E0LogY * q11EdgeS002G009082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082E0LogY) * q11EdgeS002G009082E0LogP6) / ((1 : Rat) - (q11EdgeS002G009082E0LogY ^ 2))))) = N3.frac (-589568571883021689126453638219361066478591661584604246893218530305032742583296816612185626892320011223610508837561464365875751076984722704712399) (1792406665116357600310764587543564777077911750213741462634803239169864013479488883647564566335112107836242594915520470804414410774282240000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G009082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1792406665116357600310764587543564777077911750213741462634803239169864013479488883647564566335112107836242594915520470804414410774282240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (87519856695134648452674052126150623880757409678405344855215001912591016283178168146853738590581645890441532954859397988496797401088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-589568571883021689126453638219361066478591661584604246893218530305032742583296816612185626892320011223610508837561464365875751076984722704712399 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 1792406665116357600310764587543564777077911750213741462634803239169864013479488883647564566335112107836242594915520470804414410774282240000000000) * (87519856695134648452674052126150623880757409678405344855215001912591016283178168146853738590581645890441532954859397988496797401088000000000000000000000 : Int) = (153204897809753435183275538316493465216886774290438252031196758422470641342125116394606661981842774628565975261152753118902299465928093614601309729915213 : Int) * 1792406665116357600310764587543564777077911750213741462634803239169864013479488883647564566335112107836242594915520470804414410774282240000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G009082E0LogY * q11EdgeS002G009082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082E0LogY) * q11EdgeS002G009082E0LogP6) / ((1 : Rat) - (q11EdgeS002G009082E0LogY ^ 2))))) + ((q11EdgeS002G009082E0LogK : Rat) * L2.lo)) = N3.frac (153204897809753435183275538316493465216886774290438252031196758422470641342125116394606661981842774628565975261152753118902299465928093614601309729915213) (87519856695134648452674052126150623880757409678405344855215001912591016283178168146853738590581645890441532954859397988496797401088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3955384717854455536642384413983175558375008659367187211863526734408124510798836049956823231668953879623703014980758349609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (426763491694370857216848711319896375494740892908033681579715056945205717495116400868467753889312406627676808313219159715336764470067200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (8962033325581788001553822937717823885389558751068707313174016195849320067397444418237822831675560539181212974577602354022072053871411200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1301027587044300678867953705478876703126389302514553890899882714330633883614408490476321839150289093768215969498590708356888 : Int) * 426763491694370857216848711319896375494740892908033681579715056945205717495116400868467753889312406627676808313219159715336764470067200000000000 + (50258394324586651150364425556662735430947569337703125975901938408950679882622221541162297482160679250294084132228361789202650706312607 : Int) * 3955384717854455536642384413983175558375008659367187211863526734408124510798836049956823231668953879623703014980758349609375) * (8962033325581788001553822937717823885389558751068707313174016195849320067397444418237822831675560539181212974577602354022072053871411200000000000 : Int) = (-2947842857304255883999628842781499459013123419823223322282561360537282299740555527990794829732783561867304015675455788275787560238412283858432501 : Int) * 3955384717854455536642384413983175558375008659367187211863526734408124510798836049956823231668953879623703014980758349609375 * 426763491694370857216848711319896375494740892908033681579715056945205717495116400868467753889312406627676808313219159715336764470067200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G009082E0LogY * q11EdgeS002G009082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082E0LogY) * q11EdgeS002G009082E0LogP6) / ((1 : Rat) - (q11EdgeS002G009082E0LogY ^ 2))))) = N3.frac (-2947842857304255883999628842781499459013123419823223322282561360537282299740555527990794829732783561867304015675455788275787560238412283858432501) (8962033325581788001553822937717823885389558751068707313174016195849320067397444418237822831675560539181212974577602354022072053871411200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (8962033325581788001553822937717823885389558751068707313174016195849320067397444418237822831675560539181212974577602354022072053871411200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (791314677264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (8962033325581788001553822937717823885389558751068707313174016195849320067397444418237822831675560539181212974577602354022072053871411200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2947842857304255883999628842781499459013123419823223322282561360537282299740555527990794829732783561867304015675455788275787560238412283858432501 : Int) * 791314677264 + (1 : Int) * 8962033325581788001553822937717823885389558751068707313174016195849320067397444418237822831675560539181212974577602354022072053871411200000000000) * (8962033325581788001553822937717823885389558751068707313174016195849320067397444418237822831675560539181212974577602354022072053871411200000000000 : Int) = (-2947842857292930385328773460236322678542778177078258521552095445116973452714219146197076829953163309872589890067778371451948256784511483858432501 : Int) * 8962033325581788001553822937717823885389558751068707313174016195849320067397444418237822831675560539181212974577602354022072053871411200000000000 * 791314677264 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G009082E0LogY * q11EdgeS002G009082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082E0LogY) * q11EdgeS002G009082E0LogP6) / ((1 : Rat) - (q11EdgeS002G009082E0LogY ^ 2))))) + ((q11EdgeS002G009082E0LogUp - q11EdgeS002G009082E0LogDown) / q11EdgeS002G009082E0LogDown)) = N3.frac (-2947842857292930385328773460236322678542778177078258521552095445116973452714219146197076829953163309872589890067778371451948256784511483858432501) (8962033325581788001553822937717823885389558751068707313174016195849320067397444418237822831675560539181212974577602354022072053871411200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G009082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (8962033325581788001553822937717823885389558751068707313174016195849320067397444418237822831675560539181212974577602354022072053871411200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (87519856695134648452674052126150623880757409678405344855215001912591016283178168146853738590581645890441532954859397988496797401088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2947842857292930385328773460236322678542778177078258521552095445116973452714219146197076829953163309872589890067778371451948256784511483858432501 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 8962033325581788001553822937717823885389558751068707313174016195849320067397444418237822831675560539181212974577602354022072053871411200000000000) * (87519856695134648452674052126150623880757409678405344855215001912591016283178168146853738590581645890441532954859397988496797401088000000000000000000000 : Int) = (153204897830477830303689413617638270078750461787097589771139784620335840386478504924405482926282511733059882708565405775103218777687321512327830336962227 : Int) * 8962033325581788001553822937717823885389558751068707313174016195849320067397444418237822831675560539181212974577602354022072053871411200000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G009082E0LogY * q11EdgeS002G009082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082E0LogY) * q11EdgeS002G009082E0LogP6) / ((1 : Rat) - (q11EdgeS002G009082E0LogY ^ 2))))) + ((q11EdgeS002G009082E0LogUp - q11EdgeS002G009082E0LogDown) / q11EdgeS002G009082E0LogDown)) + ((q11EdgeS002G009082E0LogK : Rat) * L2.hi)) = N3.frac (153204897830477830303689413617638270078750461787097589771139784620335840386478504924405482926282511733059882708565405775103218777687321512327830336962227) (87519856695134648452674052126150623880757409678405344855215001912591016283178168146853738590581645890441532954859397988496797401088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (87519856695134648452674052126150623880757409678405344855215001912591016283178168146853738590581645890441532954859397988496797401088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1924712550214 : Int) * 87519856695134648452674052126150623880757409678405344855215001912591016283178168146853738590581645890441532954859397988496797401088000000000000000000000 ≤ (153204897809753435183275538316493465216886774290438252031196758422470641342125116394606661981842774628565975261152753118902299465928093614601309729915213 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1305538112352070461852480466290659165352982148295257971390290868816443227673599771257584585673507988055433703675397872241762525965662400622768095756288 rfl
  have hInt115 : (153204897809753435183275538316493465216886774290438252031196758422470641342125116394606661981842774628565975261152753118902299465928093614601309729915213 : Int) * 1099511627776 < ((1924712550214 : Int)+1) * 87519856695134648452674052126150623880757409678405344855215001912591016283178168146853738590581645890441532954859397988496797401088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86214318582782577990821571659859964715404427530110086883824711043774573055504568375596154004908137902386099251184000116255034875122337599377231904243711 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G009082E0LogY * q11EdgeS002G009082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082E0LogY) * q11EdgeS002G009082E0LogP6) / ((1 : Rat) - (q11EdgeS002G009082E0LogY ^ 2))))) + ((q11EdgeS002G009082E0LogK : Rat) * L2.lo))) = N3.frac (1924712550214) 1099511627776 := root129_rdn_cert (1924712550214 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (87519856695134648452674052126150623880757409678405344855215001912591016283178168146853738590581645890441532954859397988496797401088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1924712550475 : Int)-1) * 87519856695134648452674052126150623880757409678405344855215001912591016283178168146853738590581645890441532954859397988496797401088000000000000000000000 < (153204897830477830303689413617638270078750461787097589771139784620335840386478504924405482926282511733059882708565405775103218777687321512327830336962227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32856210896595031944605517620750314646113466357811303929667051074386053381818980015782551134046758652631707037794813443096722261322784739692787796017151 rfl
  have hInt119 : (153204897830477830303689413617638270078750461787097589771139784620335840386478504924405482926282511733059882708565405775103218777687321512327830336962227 : Int) * 1099511627776 ≤ (1924712550475 : Int) * 87519856695134648452674052126150623880757409678405344855215001912591016283178168146853738590581645890441532954859397988496797401088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54663645798539616508068534505400309234643943320594040925547950838204962901359188131071187456534887237809825917064584545400075139765215260307212203982848 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G009082E0LogY * q11EdgeS002G009082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082E0LogY) * q11EdgeS002G009082E0LogP6) / ((1 : Rat) - (q11EdgeS002G009082E0LogY ^ 2))))) + ((q11EdgeS002G009082E0LogUp - q11EdgeS002G009082E0LogDown) / q11EdgeS002G009082E0LogDown)) + ((q11EdgeS002G009082E0LogK : Rat) * L2.hi))) = N3.frac (1924712550475) 1099511627776 := root129_rup_cert (1924712550475 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G009082E0LogPositive.lo = N3.frac (962356275107) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G009082E0LogPositive.hi = N3.frac (1924712550475) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1924712550214 : Int) * 549755813888 = (962356275107 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G009082E0LogY * q11EdgeS002G009082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082E0LogY) * q11EdgeS002G009082E0LogP6) / ((1 : Rat) - (q11EdgeS002G009082E0LogY ^ 2))))) + ((q11EdgeS002G009082E0LogK : Rat) * L2.lo))) = q11EdgeS002G009082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1924712550475 : Int) * 1099511627776 = (1924712550475 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G009082E0LogY * q11EdgeS002G009082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082E0LogY) * q11EdgeS002G009082E0LogP6) / ((1 : Rat) - (q11EdgeS002G009082E0LogY ^ 2))))) + ((q11EdgeS002G009082E0LogUp - q11EdgeS002G009082E0LogDown) / q11EdgeS002G009082E0LogDown)) + ((q11EdgeS002G009082E0LogK : Rat) * L2.hi))) = q11EdgeS002G009082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G009082E0LogValue : QI := ⟨((962356275107 : Rat) / 549755813888), ((1924712550475 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G009082E0LogValue_exact : logI q11EdgeS002G009082E0LogArgument = q11EdgeS002G009082E0LogValue := by
  refine q11LogI082_exact q11EdgeS002G009082E0LogArgument q11EdgeS002G009082E0LogK q11EdgeS002G009082E0LogPositive q11EdgeS002G009082E0LogValue q11EdgeS002G009082E0LogK_exact q11EdgeS002G009082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082E0LogArgument = N3.frac (567591168090900807693968623322792446604321) (98581687391410157710469410639008025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98581687391410157710469410639008025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98581687391410157710469410639008024999999 rfl
  have hInt7 : (0 : Int) * 98581687391410157710469410639008025000000 < (567591168090900807693968623322792446604321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 567591168090900807693968623322792446604320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G009082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G009082E0LogPositive.lo = N3.frac (962356275107) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G009082E0LogPositive.hi = N3.frac (1924712550475) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G009082E0LogValue.lo = N3.frac (962356275107) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G009082E0LogValue.hi = N3.frac (1924712550475) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (962356275107 : Int) * 549755813888 = (962356275107 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G009082E0LogPositive.lo = q11EdgeS002G009082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1924712550475 : Int) * 1099511627776 = (1924712550475 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G009082E0LogPositive.hi = q11EdgeS002G009082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G009082E0AtanMagnitude : Rat := ((15995279219129715263 : Rat) / 1046847737500000000)
def q11EdgeS002G009082E0AtanReduced : Rat := ((1046847737500000000 : Rat) / 15995279219129715263)
def q11EdgeS002G009082E0AtanRatio : Rat := ((1046847737500000000 : Rat) / 15995279219129715263)
def q11EdgeS002G009082E0AtanDown : Rat := ((71960060473 : Rat) / 1099511627776)
def q11EdgeS002G009082E0AtanUp : Rat := ((35980030237 : Rat) / 549755813888)
def q11EdgeS002G009082E0AtanIndex : Nat := 0
theorem q11EdgeS002G009082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G009082E0AtanArgument = q11EdgeS002G009082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS002G009082E0AtanArgument = N3.frac (15995279219129715263) (1046847737500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1046847737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1046847737499999999 rfl
  have hInt5 : (0 : Int) * 1046847737500000000 ≤ (15995279219129715263 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15995279219129715263 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G009082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G009082E0AtanMagnitude = N3.frac (15995279219129715263) (1046847737500000000) := rfl
  have hInt8 : (1046847737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1046847737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (15995279219129715263 : Int) * 1046847737500000000 = (15995279219129715263 : Int) * 1046847737500000000 := rfl
  have hBridge11 : q11EdgeS002G009082E0AtanArgument = q11EdgeS002G009082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G009082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS002G009082E0AtanMagnitude = q11EdgeS002G009082E0AtanReduced := by
  have hBridge1 : q11EdgeS002G009082E0AtanMagnitude = N3.frac (15995279219129715263) (1046847737500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1046847737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1046847737499999999 rfl
  have hInt5 : (1 : Int) * 1046847737500000000 < (15995279219129715263 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14948431481629715262 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G009082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1046847737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15995279219129715263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (15995279219129715263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1046847737500000000 * (15995279219129715263 : Int) = (1046847737500000000 : Int) * 1 * (15995279219129715263 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G009082E0AtanMagnitude) = N3.frac (1046847737500000000) (15995279219129715263) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G009082E0AtanReduced = N3.frac (1046847737500000000) (15995279219129715263) := rfl
  have hInt14 : (15995279219129715263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (15995279219129715263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1046847737500000000 : Int) * 15995279219129715263 = (1046847737500000000 : Int) * 15995279219129715263 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G009082E0AtanMagnitude) = q11EdgeS002G009082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G009082E0AtanIndex_exact : atIdx q11EdgeS002G009082E0AtanReduced = q11EdgeS002G009082E0AtanIndex := by
  have hBridge1 : q11EdgeS002G009082E0AtanReduced = N3.frac (1046847737500000000) (15995279219129715263) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (15995279219129715263 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15995279219129715262 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1046847737500000000 : Int) * 8 < (1 : Int) * 15995279219129715263 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7620497319129715262 rfl
  have hBridge13 : q11EdgeS002G009082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G009082E0AtanIndex]
theorem q11EdgeS002G009082E0AtanRatio_exact : (q11EdgeS002G009082E0AtanReduced - (q11EdgeS002G009082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS002G009082E0AtanReduced * ((q11EdgeS002G009082E0AtanIndex : Rat) / 4)) = q11EdgeS002G009082E0AtanRatio := by
  have hBridge1 : q11EdgeS002G009082E0AtanReduced = N3.frac (1046847737500000000) (15995279219129715263) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G009082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G009082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G009082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G009082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (15995279219129715263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15995279219129715263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1046847737500000000 : Int) * 1 - (0 : Int) * 15995279219129715263) * (15995279219129715263 : Int) = (1046847737500000000 : Int) * 15995279219129715263 * 1 := rfl
  have hBridge16 : (q11EdgeS002G009082E0AtanReduced - ((q11EdgeS002G009082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (1046847737500000000) (15995279219129715263) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (15995279219129715263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1046847737500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 15995279219129715263 * 1 := rfl
  have hBridge22 : (q11EdgeS002G009082E0AtanReduced * ((q11EdgeS002G009082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G009082E0AtanReduced * ((q11EdgeS002G009082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (15995279219129715263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15995279219129715263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1046847737500000000 : Int) * 1 * (15995279219129715263 : Int) = (1046847737500000000 : Int) * 15995279219129715263 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G009082E0AtanReduced - ((q11EdgeS002G009082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G009082E0AtanReduced * ((q11EdgeS002G009082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1046847737500000000) (15995279219129715263) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G009082E0AtanRatio = N3.frac (1046847737500000000) (15995279219129715263) := rfl
  have hInt35 : (15995279219129715263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (15995279219129715263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1046847737500000000 : Int) * 15995279219129715263 = (1046847737500000000 : Int) * 15995279219129715263 := rfl
  have hBridge38 : ((q11EdgeS002G009082E0AtanReduced - ((q11EdgeS002G009082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G009082E0AtanReduced * ((q11EdgeS002G009082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G009082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G009082E0AtanDown_exact : rdn q11EdgeS002G009082E0AtanRatio = q11EdgeS002G009082E0AtanDown := by
  have hBridge1 : q11EdgeS002G009082E0AtanRatio = N3.frac (1046847737500000000) (15995279219129715263) := rfl
  have hInt2 : 0 < (15995279219129715263 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (71960060473 : Int) * 15995279219129715263 ≤ (1046847737500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1153228043248900601 rfl
  have hInt4 : (1046847737500000000 : Int) * 1099511627776 < ((71960060473 : Int)+1) * 15995279219129715263 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14842051175880814661 rfl
  have hBridge5 : (rdn q11EdgeS002G009082E0AtanRatio) = N3.frac (71960060473) 1099511627776 := root129_rdn_cert (71960060473 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G009082E0AtanDown = N3.frac (71960060473) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (71960060473 : Int) * 1099511627776 = (71960060473 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G009082E0AtanRatio) = q11EdgeS002G009082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G009082E0AtanUp_exact : rup q11EdgeS002G009082E0AtanRatio = q11EdgeS002G009082E0AtanUp := by
  have hBridge1 : q11EdgeS002G009082E0AtanRatio = N3.frac (1046847737500000000) (15995279219129715263) := rfl
  have hInt2 : 0 < (15995279219129715263 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((71960060474 : Int)-1) * 15995279219129715263 < (1046847737500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1153228043248900600 rfl
  have hInt4 : (1046847737500000000 : Int) * 1099511627776 ≤ (71960060474 : Int) * 15995279219129715263 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14842051175880814662 rfl
  have hBridge5 : (rup q11EdgeS002G009082E0AtanRatio) = N3.frac (71960060474) 1099511627776 := root129_rup_cert (71960060474 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G009082E0AtanUp = N3.frac (35980030237) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (71960060474 : Int) * 549755813888 = (35980030237 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G009082E0AtanRatio) = q11EdgeS002G009082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G009082E0AtanH0 : Rat := ((1276393354186101524097597257098206354376301310875504155857955966836447183683455627934708431782392967190744273780370317746979 : Rat) / (495 * 2 ^ 400))
def q11EdgeS002G009082E0AtanH1 : Rat := ((351534854498238693798888670992511377215217556353191897073084533226941124632115479389497696907074029 : Rat) / (495 * 2 ^ 320))
def q11EdgeS002G009082E0AtanH2 : Rat := ((174384468850389372370343603659823978023835070048787119618579897233266349059 : Rat) / (495 * 2 ^ 240))
def q11EdgeS002G009082E0AtanH3 : Rat := ((144208322117271595452412421854931010685039337323999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G009082E0AtanH4 : Rat := ((13251579763031420568914375 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G009082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G009082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G009082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G009082E0AtanP1 : Rat := ((5178250303277816983729 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G009082E0AtanP2 : Rat := ((26814276203396803569423662916222279450745441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G009082E0AtanP3 : Rat := ((138851033882414649048303565703075065063476959134433660239217929489 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G009082E0AtanP4 : Rat := ((719005408312052098226882218991812660744678165667405313575146649969755606931530582284481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G009082E0AtanP5 : Rat := ((3723189973650274410017230992367364312204413749759046213218876261902476572102583589761383721843336553626209649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G009082E0AtanP6 : Rat := ((19279609610215460888034446845951437074200050671941456121430441428004394277109229497181340115810125979789771556881617269004175801121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G009082E0AtanH6_exact : hsum (-q11EdgeS002G009082E0AtanDown ^ 2) 6 0 = q11EdgeS002G009082E0AtanH6 := by
  have hBridge1 : q11EdgeS002G009082E0AtanDown = N3.frac (71960060473) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71960060473 : Int) * (71960060473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5178250303277816983729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082E0AtanDown * q11EdgeS002G009082E0AtanDown) = N3.frac (5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082E0AtanDown ^ 2) = (q11EdgeS002G009082E0AtanDown * q11EdgeS002G009082E0AtanDown) := pow_two q11EdgeS002G009082E0AtanDown
  have hBridge8 : (q11EdgeS002G009082E0AtanDown ^ 2) = N3.frac (5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082E0AtanDown ^ 2)) = N3.frac (-5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G009082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G009082E0AtanH5_exact : hsum (-q11EdgeS002G009082E0AtanDown ^ 2) 5 1 = q11EdgeS002G009082E0AtanH5 := by
  have hBridge1 : q11EdgeS002G009082E0AtanDown = N3.frac (71960060473) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71960060473 : Int) * (71960060473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5178250303277816983729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082E0AtanDown * q11EdgeS002G009082E0AtanDown) = N3.frac (5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082E0AtanDown ^ 2) = (q11EdgeS002G009082E0AtanDown * q11EdgeS002G009082E0AtanDown) := pow_two q11EdgeS002G009082E0AtanDown
  have hBridge8 : (q11EdgeS002G009082E0AtanDown ^ 2) = N3.frac (5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082E0AtanDown ^ 2)) = N3.frac (-5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5178250303277816983729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G009082E0AtanDown ^ 2)) * q11EdgeS002G009082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G009082E0AtanDown ^ 2)) * q11EdgeS002G009082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G009082E0AtanDown ^ 2)) * q11EdgeS002G009082E0AtanH6)) = q11EdgeS002G009082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082E0AtanDown ^ 2) 5 0 q11EdgeS002G009082E0AtanH6 q11EdgeS002G009082E0AtanH5 q11EdgeS002G009082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_22a696a4b03ad8d6 : q11EdgeS002G009082E0AtanH4 = N3.frac (13251579763031420568914375) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G009082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082E0AtanH4_exact : hsum (-q11EdgeS002G009082E0AtanDown ^ 2) 4 2 = q11EdgeS002G009082E0AtanH4 := by
  have hBridge1 : q11EdgeS002G009082E0AtanDown = N3.frac (71960060473) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71960060473 : Int) * (71960060473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5178250303277816983729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082E0AtanDown * q11EdgeS002G009082E0AtanDown) = N3.frac (5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082E0AtanDown ^ 2) = (q11EdgeS002G009082E0AtanDown * q11EdgeS002G009082E0AtanDown) := pow_two q11EdgeS002G009082E0AtanDown
  have hBridge8 : (q11EdgeS002G009082E0AtanDown ^ 2) = N3.frac (5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082E0AtanDown ^ 2)) = N3.frac (-5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082E0AtanH4 = N3.frac (13251579763031420568914375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_22a696a4b03ad8d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5178250303277816983729 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5178250303277816983729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G009082E0AtanDown ^ 2)) * q11EdgeS002G009082E0AtanH5) = N3.frac (-5178250303277816983729) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5178250303277816983729 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13251579763031420568914375 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G009082E0AtanDown ^ 2)) * q11EdgeS002G009082E0AtanH5)) = N3.frac (13251579763031420568914375) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13251579763031420568914375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13251579763031420568914375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G009082E0AtanDown ^ 2)) * q11EdgeS002G009082E0AtanH5)) = q11EdgeS002G009082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082E0AtanDown ^ 2) 4 1 q11EdgeS002G009082E0AtanH5 q11EdgeS002G009082E0AtanH4 q11EdgeS002G009082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fb66cddf92515ad1 : q11EdgeS002G009082E0AtanH3 = N3.frac (144208322117271595452412421854931010685039337323999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G009082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082E0AtanH3_exact : hsum (-q11EdgeS002G009082E0AtanDown ^ 2) 3 3 = q11EdgeS002G009082E0AtanH3 := by
  have hBridge1 : q11EdgeS002G009082E0AtanDown = N3.frac (71960060473) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71960060473 : Int) * (71960060473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5178250303277816983729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082E0AtanDown * q11EdgeS002G009082E0AtanDown) = N3.frac (5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082E0AtanDown ^ 2) = (q11EdgeS002G009082E0AtanDown * q11EdgeS002G009082E0AtanDown) := pow_two q11EdgeS002G009082E0AtanDown
  have hBridge8 : (q11EdgeS002G009082E0AtanDown ^ 2) = N3.frac (5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082E0AtanDown ^ 2)) = N3.frac (-5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082E0AtanH3 = N3.frac (144208322117271595452412421854931010685039337323999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fb66cddf92515ad1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082E0AtanH4 = N3.frac (13251579763031420568914375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_22a696a4b03ad8d6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5178250303277816983729 : Int) * (13251579763031420568914375 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-68619996926827635678910940568715465842569204375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082E0AtanDown ^ 2)) * q11EdgeS002G009082E0AtanH4) = N3.frac (-68619996926827635678910940568715465842569204375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-68619996926827635678910940568715465842569204375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144208322117271595452412421854931010685039337323999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G009082E0AtanDown ^ 2)) * q11EdgeS002G009082E0AtanH4)) = N3.frac (144208322117271595452412421854931010685039337323999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144208322117271595452412421854931010685039337323999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144208322117271595452412421854931010685039337323999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G009082E0AtanDown ^ 2)) * q11EdgeS002G009082E0AtanH4)) = q11EdgeS002G009082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082E0AtanDown ^ 2) 3 2 q11EdgeS002G009082E0AtanH4 q11EdgeS002G009082E0AtanH3 q11EdgeS002G009082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_72b501d8ea25d39d : q11EdgeS002G009082E0AtanH2 = N3.frac (174384468850389372370343603659823978023835070048787119618579897233266349059) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G009082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082E0AtanH2_exact : hsum (-q11EdgeS002G009082E0AtanDown ^ 2) 2 4 = q11EdgeS002G009082E0AtanH2 := by
  have hBridge1 : q11EdgeS002G009082E0AtanDown = N3.frac (71960060473) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71960060473 : Int) * (71960060473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5178250303277816983729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082E0AtanDown * q11EdgeS002G009082E0AtanDown) = N3.frac (5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082E0AtanDown ^ 2) = (q11EdgeS002G009082E0AtanDown * q11EdgeS002G009082E0AtanDown) := pow_two q11EdgeS002G009082E0AtanDown
  have hBridge8 : (q11EdgeS002G009082E0AtanDown ^ 2) = N3.frac (5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082E0AtanDown ^ 2)) = N3.frac (-5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082E0AtanH2 = N3.frac (174384468850389372370343603659823978023835070048787119618579897233266349059) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_72b501d8ea25d39d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082E0AtanH3 = N3.frac (144208322117271595452412421854931010685039337323999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fb66cddf92515ad1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5178250303277816983729 : Int) * (144208322117271595452412421854931010685039337323999 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-106678112534135251680569782744991008617167148379831447091823338940601753 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082E0AtanDown ^ 2)) * q11EdgeS002G009082E0AtanH3) = N3.frac (-106678112534135251680569782744991008617167148379831447091823338940601753) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-106678112534135251680569782744991008617167148379831447091823338940601753 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174384468850389372370343603659823978023835070048787119618579897233266349059 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G009082E0AtanDown ^ 2)) * q11EdgeS002G009082E0AtanH3)) = N3.frac (174384468850389372370343603659823978023835070048787119618579897233266349059) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174384468850389372370343603659823978023835070048787119618579897233266349059 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174384468850389372370343603659823978023835070048787119618579897233266349059 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G009082E0AtanDown ^ 2)) * q11EdgeS002G009082E0AtanH3)) = q11EdgeS002G009082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082E0AtanDown ^ 2) 2 3 q11EdgeS002G009082E0AtanH3 q11EdgeS002G009082E0AtanH2 q11EdgeS002G009082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_de3834fdd91a125e : q11EdgeS002G009082E0AtanH1 = N3.frac (351534854498238693798888670992511377215217556353191897073084533226941124632115479389497696907074029) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G009082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082E0AtanH1_exact : hsum (-q11EdgeS002G009082E0AtanDown ^ 2) 1 5 = q11EdgeS002G009082E0AtanH1 := by
  have hBridge1 : q11EdgeS002G009082E0AtanDown = N3.frac (71960060473) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71960060473 : Int) * (71960060473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5178250303277816983729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082E0AtanDown * q11EdgeS002G009082E0AtanDown) = N3.frac (5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082E0AtanDown ^ 2) = (q11EdgeS002G009082E0AtanDown * q11EdgeS002G009082E0AtanDown) := pow_two q11EdgeS002G009082E0AtanDown
  have hBridge8 : (q11EdgeS002G009082E0AtanDown ^ 2) = N3.frac (5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082E0AtanDown ^ 2)) = N3.frac (-5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082E0AtanH1 = N3.frac (351534854498238693798888670992511377215217556353191897073084533226941124632115479389497696907074029) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_de3834fdd91a125e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082E0AtanH2 = N3.frac (174384468850389372370343603659823978023835070048787119618579897233266349059) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_72b501d8ea25d39d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-5178250303277816983729 : Int) * (174384468850389372370343603659823978023835070048787119618579897233266349059 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-903006428711469796289910525464721694228689835655809968177332063725130121690211364291047437461011 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082E0AtanDown ^ 2)) * q11EdgeS002G009082E0AtanH2) = N3.frac (-903006428711469796289910525464721694228689835655809968177332063725130121690211364291047437461011) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-903006428711469796289910525464721694228689835655809968177332063725130121690211364291047437461011 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351534854498238693798888670992511377215217556353191897073084533226941124632115479389497696907074029 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G009082E0AtanDown ^ 2)) * q11EdgeS002G009082E0AtanH2)) = N3.frac (351534854498238693798888670992511377215217556353191897073084533226941124632115479389497696907074029) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351534854498238693798888670992511377215217556353191897073084533226941124632115479389497696907074029 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351534854498238693798888670992511377215217556353191897073084533226941124632115479389497696907074029 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G009082E0AtanDown ^ 2)) * q11EdgeS002G009082E0AtanH2)) = q11EdgeS002G009082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082E0AtanDown ^ 2) 1 4 q11EdgeS002G009082E0AtanH2 q11EdgeS002G009082E0AtanH1 q11EdgeS002G009082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a0f555e67823cefd : q11EdgeS002G009082E0AtanH0 = N3.frac (1276393354186101524097597257098206354376301310875504155857955966836447183683455627934708431782392967190744273780370317746979) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G009082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082E0AtanH0_exact : hsum (-q11EdgeS002G009082E0AtanDown ^ 2) 0 6 = q11EdgeS002G009082E0AtanH0 := by
  have hBridge1 : q11EdgeS002G009082E0AtanDown = N3.frac (71960060473) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71960060473 : Int) * (71960060473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5178250303277816983729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082E0AtanDown * q11EdgeS002G009082E0AtanDown) = N3.frac (5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082E0AtanDown ^ 2) = (q11EdgeS002G009082E0AtanDown * q11EdgeS002G009082E0AtanDown) := pow_two q11EdgeS002G009082E0AtanDown
  have hBridge8 : (q11EdgeS002G009082E0AtanDown ^ 2) = N3.frac (5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082E0AtanDown ^ 2)) = N3.frac (-5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082E0AtanH0 = N3.frac (1276393354186101524097597257098206354376301310875504155857955966836447183683455627934708431782392967190744273780370317746979) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a0f555e67823cefd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082E0AtanH1 = N3.frac (351534854498238693798888670992511377215217556353191897073084533226941124632115479389497696907074029) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_de3834fdd91a125e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-5178250303277816983729 : Int) * (351534854498238693798888670992511377215217556353191897073084533226941124632115479389497696907074029 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-1820335466918227782082733043284523416903056574961482993220414651173389214880763406966018091275259370027796346139691474141 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082E0AtanDown ^ 2)) * q11EdgeS002G009082E0AtanH1) = N3.frac (-1820335466918227782082733043284523416903056574961482993220414651173389214880763406966018091275259370027796346139691474141) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-1820335466918227782082733043284523416903056574961482993220414651173389214880763406966018091275259370027796346139691474141 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1276393354186101524097597257098206354376301310875504155857955966836447183683455627934708431782392967190744273780370317746979 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G009082E0AtanDown ^ 2)) * q11EdgeS002G009082E0AtanH1)) = N3.frac (1276393354186101524097597257098206354376301310875504155857955966836447183683455627934708431782392967190744273780370317746979) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1276393354186101524097597257098206354376301310875504155857955966836447183683455627934708431782392967190744273780370317746979 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1276393354186101524097597257098206354376301310875504155857955966836447183683455627934708431782392967190744273780370317746979 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G009082E0AtanDown ^ 2)) * q11EdgeS002G009082E0AtanH1)) = q11EdgeS002G009082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082E0AtanDown ^ 2) 0 5 q11EdgeS002G009082E0AtanH1 q11EdgeS002G009082E0AtanH0 q11EdgeS002G009082E0AtanH1_exact hBridge33
theorem q11EdgeS002G009082E0AtanP0_exact : (q11EdgeS002G009082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G009082E0AtanP0 := by
  have hBridge1 : q11EdgeS002G009082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G009082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bcd5d09e7c859bed : q11EdgeS002G009082E0AtanP1 = N3.frac (5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G009082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082E0AtanP1_exact : (q11EdgeS002G009082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G009082E0AtanP1 := by
  have hBridge1 : q11EdgeS002G009082E0AtanP1 = N3.frac (5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bcd5d09e7c859bed
  have hBridge2 : q11EdgeS002G009082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G009082E0AtanDown = N3.frac (71960060473) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71960060473 : Int) * (71960060473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5178250303277816983729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082E0AtanDown * q11EdgeS002G009082E0AtanDown) = N3.frac (5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082E0AtanDown ^ 2) = (q11EdgeS002G009082E0AtanDown * q11EdgeS002G009082E0AtanDown) := pow_two q11EdgeS002G009082E0AtanDown
  have hBridge10 : (q11EdgeS002G009082E0AtanDown ^ 2) = N3.frac (5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5178250303277816983729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5178250303277816983729 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082E0AtanP0 * (q11EdgeS002G009082E0AtanDown ^ 2)) = N3.frac (5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5178250303277816983729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5178250303277816983729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082E0AtanP0 * (q11EdgeS002G009082E0AtanDown ^ 2)) = q11EdgeS002G009082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082E0AtanDown ^ 2) 0 q11EdgeS002G009082E0AtanP0 q11EdgeS002G009082E0AtanP1 q11EdgeS002G009082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_48ee4b66aabe3604 : q11EdgeS002G009082E0AtanP2 = N3.frac (26814276203396803569423662916222279450745441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G009082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082E0AtanP2_exact : (q11EdgeS002G009082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G009082E0AtanP2 := by
  have hBridge1 : q11EdgeS002G009082E0AtanP2 = N3.frac (26814276203396803569423662916222279450745441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_48ee4b66aabe3604
  have hBridge2 : q11EdgeS002G009082E0AtanP1 = N3.frac (5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bcd5d09e7c859bed
  have hBridge3 : q11EdgeS002G009082E0AtanDown = N3.frac (71960060473) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71960060473 : Int) * (71960060473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5178250303277816983729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082E0AtanDown * q11EdgeS002G009082E0AtanDown) = N3.frac (5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082E0AtanDown ^ 2) = (q11EdgeS002G009082E0AtanDown * q11EdgeS002G009082E0AtanDown) := pow_two q11EdgeS002G009082E0AtanDown
  have hBridge10 : (q11EdgeS002G009082E0AtanDown ^ 2) = N3.frac (5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5178250303277816983729 : Int) * (5178250303277816983729 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (26814276203396803569423662916222279450745441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082E0AtanP1 * (q11EdgeS002G009082E0AtanDown ^ 2)) = N3.frac (26814276203396803569423662916222279450745441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26814276203396803569423662916222279450745441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (26814276203396803569423662916222279450745441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082E0AtanP1 * (q11EdgeS002G009082E0AtanDown ^ 2)) = q11EdgeS002G009082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082E0AtanDown ^ 2) 1 q11EdgeS002G009082E0AtanP1 q11EdgeS002G009082E0AtanP2 q11EdgeS002G009082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8ef0c3405a237e55 : q11EdgeS002G009082E0AtanP3 = N3.frac (138851033882414649048303565703075065063476959134433660239217929489) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G009082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082E0AtanP3_exact : (q11EdgeS002G009082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G009082E0AtanP3 := by
  have hBridge1 : q11EdgeS002G009082E0AtanP3 = N3.frac (138851033882414649048303565703075065063476959134433660239217929489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8ef0c3405a237e55
  have hBridge2 : q11EdgeS002G009082E0AtanP2 = N3.frac (26814276203396803569423662916222279450745441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_48ee4b66aabe3604
  have hBridge3 : q11EdgeS002G009082E0AtanDown = N3.frac (71960060473) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71960060473 : Int) * (71960060473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5178250303277816983729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082E0AtanDown * q11EdgeS002G009082E0AtanDown) = N3.frac (5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082E0AtanDown ^ 2) = (q11EdgeS002G009082E0AtanDown * q11EdgeS002G009082E0AtanDown) := pow_two q11EdgeS002G009082E0AtanDown
  have hBridge10 : (q11EdgeS002G009082E0AtanDown ^ 2) = N3.frac (5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26814276203396803569423662916222279450745441 : Int) * (5178250303277816983729 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (138851033882414649048303565703075065063476959134433660239217929489 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082E0AtanP2 * (q11EdgeS002G009082E0AtanDown ^ 2)) = N3.frac (138851033882414649048303565703075065063476959134433660239217929489) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (138851033882414649048303565703075065063476959134433660239217929489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (138851033882414649048303565703075065063476959134433660239217929489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082E0AtanP2 * (q11EdgeS002G009082E0AtanDown ^ 2)) = q11EdgeS002G009082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082E0AtanDown ^ 2) 2 q11EdgeS002G009082E0AtanP2 q11EdgeS002G009082E0AtanP3 q11EdgeS002G009082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_358582b6b09f43e4 : q11EdgeS002G009082E0AtanP4 = N3.frac (719005408312052098226882218991812660744678165667405313575146649969755606931530582284481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G009082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082E0AtanP4_exact : (q11EdgeS002G009082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G009082E0AtanP4 := by
  have hBridge1 : q11EdgeS002G009082E0AtanP4 = N3.frac (719005408312052098226882218991812660744678165667405313575146649969755606931530582284481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_358582b6b09f43e4
  have hBridge2 : q11EdgeS002G009082E0AtanP3 = N3.frac (138851033882414649048303565703075065063476959134433660239217929489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8ef0c3405a237e55
  have hBridge3 : q11EdgeS002G009082E0AtanDown = N3.frac (71960060473) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71960060473 : Int) * (71960060473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5178250303277816983729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082E0AtanDown * q11EdgeS002G009082E0AtanDown) = N3.frac (5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082E0AtanDown ^ 2) = (q11EdgeS002G009082E0AtanDown * q11EdgeS002G009082E0AtanDown) := pow_two q11EdgeS002G009082E0AtanDown
  have hBridge10 : (q11EdgeS002G009082E0AtanDown ^ 2) = N3.frac (5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (138851033882414649048303565703075065063476959134433660239217929489 : Int) * (5178250303277816983729 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (719005408312052098226882218991812660744678165667405313575146649969755606931530582284481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082E0AtanP3 * (q11EdgeS002G009082E0AtanDown ^ 2)) = N3.frac (719005408312052098226882218991812660744678165667405313575146649969755606931530582284481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (719005408312052098226882218991812660744678165667405313575146649969755606931530582284481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (719005408312052098226882218991812660744678165667405313575146649969755606931530582284481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082E0AtanP3 * (q11EdgeS002G009082E0AtanDown ^ 2)) = q11EdgeS002G009082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082E0AtanDown ^ 2) 3 q11EdgeS002G009082E0AtanP3 q11EdgeS002G009082E0AtanP4 q11EdgeS002G009082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d6cee9224e8b4185 : q11EdgeS002G009082E0AtanP5 = N3.frac (3723189973650274410017230992367364312204413749759046213218876261902476572102583589761383721843336553626209649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G009082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082E0AtanP5_exact : (q11EdgeS002G009082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G009082E0AtanP5 := by
  have hBridge1 : q11EdgeS002G009082E0AtanP5 = N3.frac (3723189973650274410017230992367364312204413749759046213218876261902476572102583589761383721843336553626209649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d6cee9224e8b4185
  have hBridge2 : q11EdgeS002G009082E0AtanP4 = N3.frac (719005408312052098226882218991812660744678165667405313575146649969755606931530582284481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_358582b6b09f43e4
  have hBridge3 : q11EdgeS002G009082E0AtanDown = N3.frac (71960060473) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71960060473 : Int) * (71960060473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5178250303277816983729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082E0AtanDown * q11EdgeS002G009082E0AtanDown) = N3.frac (5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082E0AtanDown ^ 2) = (q11EdgeS002G009082E0AtanDown * q11EdgeS002G009082E0AtanDown) := pow_two q11EdgeS002G009082E0AtanDown
  have hBridge10 : (q11EdgeS002G009082E0AtanDown ^ 2) = N3.frac (5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (719005408312052098226882218991812660744678165667405313575146649969755606931530582284481 : Int) * (5178250303277816983729 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3723189973650274410017230992367364312204413749759046213218876261902476572102583589761383721843336553626209649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082E0AtanP4 * (q11EdgeS002G009082E0AtanDown ^ 2)) = N3.frac (3723189973650274410017230992367364312204413749759046213218876261902476572102583589761383721843336553626209649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3723189973650274410017230992367364312204413749759046213218876261902476572102583589761383721843336553626209649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3723189973650274410017230992367364312204413749759046213218876261902476572102583589761383721843336553626209649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082E0AtanP4 * (q11EdgeS002G009082E0AtanDown ^ 2)) = q11EdgeS002G009082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082E0AtanDown ^ 2) 4 q11EdgeS002G009082E0AtanP4 q11EdgeS002G009082E0AtanP5 q11EdgeS002G009082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cd4997408493d71c : q11EdgeS002G009082E0AtanP6 = N3.frac (19279609610215460888034446845951437074200050671941456121430441428004394277109229497181340115810125979789771556881617269004175801121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G009082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082E0AtanP6_exact : (q11EdgeS002G009082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G009082E0AtanP6 := by
  have hBridge1 : q11EdgeS002G009082E0AtanP6 = N3.frac (19279609610215460888034446845951437074200050671941456121430441428004394277109229497181340115810125979789771556881617269004175801121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cd4997408493d71c
  have hBridge2 : q11EdgeS002G009082E0AtanP5 = N3.frac (3723189973650274410017230992367364312204413749759046213218876261902476572102583589761383721843336553626209649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d6cee9224e8b4185
  have hBridge3 : q11EdgeS002G009082E0AtanDown = N3.frac (71960060473) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71960060473 : Int) * (71960060473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5178250303277816983729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082E0AtanDown * q11EdgeS002G009082E0AtanDown) = N3.frac (5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082E0AtanDown ^ 2) = (q11EdgeS002G009082E0AtanDown * q11EdgeS002G009082E0AtanDown) := pow_two q11EdgeS002G009082E0AtanDown
  have hBridge10 : (q11EdgeS002G009082E0AtanDown ^ 2) = N3.frac (5178250303277816983729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3723189973650274410017230992367364312204413749759046213218876261902476572102583589761383721843336553626209649 : Int) * (5178250303277816983729 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (19279609610215460888034446845951437074200050671941456121430441428004394277109229497181340115810125979789771556881617269004175801121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082E0AtanP5 * (q11EdgeS002G009082E0AtanDown ^ 2)) = N3.frac (19279609610215460888034446845951437074200050671941456121430441428004394277109229497181340115810125979789771556881617269004175801121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19279609610215460888034446845951437074200050671941456121430441428004394277109229497181340115810125979789771556881617269004175801121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (19279609610215460888034446845951437074200050671941456121430441428004394277109229497181340115810125979789771556881617269004175801121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082E0AtanP5 * (q11EdgeS002G009082E0AtanDown ^ 2)) = q11EdgeS002G009082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082E0AtanDown ^ 2) 5 q11EdgeS002G009082E0AtanP5 q11EdgeS002G009082E0AtanP6 q11EdgeS002G009082E0AtanP5_exact hBridge19
def q11EdgeS002G009082E0AtanSeries : QI := ⟨((1443507548761398027544771393805242014146766572315965317921741739036603944658912533710509625428264625463859692125140099218273406298622519157743527416032941481961 : Rat) / (6435 * 2 ^ 520)), ((1443507548781487852954309516281341414220311967845289356852726936438134765366592258907695828803860296405644866028267588026173347372927326667022894340456297095191 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G009082E0AtanShifted : QI := ⟨((1443507548761398027544771393805242014146766572315965317921741739036603944658912533710509625428264625463859692125140099218273406298622519157743527416032941481961 : Rat) / (6435 * 2 ^ 520)), ((1443507548781487852954309516281341414220311967845289356852726936438134765366592258907695828803860296405644866028267588026173347372927326667022894340456297095191 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G009082E0AtanPositive : QI := ⟨((634220792174070972218522177847062494071388750479828460490821576403655239358895523584919916154388832963903760454388686444581690288784978403546012299889938782380380445018624901 : Rat) / (122737884521484375 * 2 ^ 520)), ((634220792174454155230911848311262525044123520770862128099346036963358803935641761456029566372179540793957220616022533470664629350594809180007643443581360236248574732893482107 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS002G009082E0AtanValue : QI := ⟨((1655251245791 : Rat) / 1099511627776), ((1655251245793 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_cd3c7c51577d8284 : q11EdgeS002G009082E0AtanSeries.lo = N3.frac (1443507548761398027544771393805242014146766572315965317921741739036603944658912533710509625428264625463859692125140099218273406298622519157743527416032941481961) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f05a89fbe6281d97 : q11EdgeS002G009082E0AtanSeries.hi = N3.frac (1443507548781487852954309516281341414220311967845289356852726936438134765366592258907695828803860296405644866028267588026173347372927326667022894340456297095191) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082E0AtanSeries_exact : atser q11EdgeS002G009082E0AtanRatio = q11EdgeS002G009082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G009082E0AtanRatio q11EdgeS002G009082E0AtanDown q11EdgeS002G009082E0AtanUp q11EdgeS002G009082E0AtanH0 q11EdgeS002G009082E0AtanP6 q11EdgeS002G009082E0AtanSeries
    q11EdgeS002G009082E0AtanDown_exact q11EdgeS002G009082E0AtanUp_exact q11EdgeS002G009082E0AtanH0_exact q11EdgeS002G009082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082E0AtanDown = N3.frac (71960060473) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G009082E0AtanUp = N3.frac (35980030237) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G009082E0AtanH0 = N3.frac (1276393354186101524097597257098206354376301310875504155857955966836447183683455627934708431782392967190744273780370317746979) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a0f555e67823cefd
  have hBridge7 : q11EdgeS002G009082E0AtanP6 = N3.frac (19279609610215460888034446845951437074200050671941456121430441428004394277109229497181340115810125979789771556881617269004175801121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cd4997408493d71c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (71960060473 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71960060473 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G009082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (71960060473 : Int) * (1276393354186101524097597257098206354376301310875504155857955966836447183683455627934708431782392967190744273780370317746979 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (91849342954567173370180565374785857760751510528670451629901328571721921838332005875793806846683993095695862867113916385406833953061067 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G009082E0AtanDown * q11EdgeS002G009082E0AtanH0) = N3.frac (91849342954567173370180565374785857760751510528670451629901328571721921838332005875793806846683993095695862867113916385406833953061067) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (71960060473 : Int) * (19279609610215460888034446845951437074200050671941456121430441428004394277109229497181340115810125979789771556881617269004175801121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1387361873446936524062525077141769527080689834452571466813810596422280687890515274243604617780877488891420337060056537979581599138190381190233 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G009082E0AtanDown * q11EdgeS002G009082E0AtanP6) = N3.frac (1387361873446936524062525077141769527080689834452571466813810596422280687890515274243604617780877488891420337060056537979581599138190381190233) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1387361873446936524062525077141769527080689834452571466813810596422280687890515274243604617780877488891420337060056537979581599138190381190233 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1387361873446936524062525077141769527080689834452571466813810596422280687890515274243604617780877488891420337060056537979581599138190381190233 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G009082E0AtanDown * q11EdgeS002G009082E0AtanP6) / (13 : Rat)) = N3.frac (1387361873446936524062525077141769527080689834452571466813810596422280687890515274243604617780877488891420337060056537979581599138190381190233) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((91849342954567173370180565374785857760751510528670451629901328571721921838332005875793806846683993095695862867113916385406833953061067 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1387361873446936524062525077141769527080689834452571466813810596422280687890515274243604617780877488891420337060056537979581599138190381190233 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1443507548761398027544771393805242014146766572315965317921741739036603944658912533710509625428264625463859692125140099218273406298622519157743527416032941481961 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G009082E0AtanDown * q11EdgeS002G009082E0AtanH0) - ((q11EdgeS002G009082E0AtanDown * q11EdgeS002G009082E0AtanP6) / (13 : Rat))) = N3.frac (1443507548761398027544771393805242014146766572315965317921741739036603944658912533710509625428264625463859692125140099218273406298622519157743527416032941481961) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((91849342954567173370180565374785857760751510528670451629901328571721921838332005875793806846683993095695862867113916385406833953061067 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1387361873446936524062525077141769527080689834452571466813810596422280687890515274243604617780877488891420337060056537979581599138190381190233 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1443507548761399401033026106272400836046592942667797127804677847082356090331402991768390637038386126632431295193854101724407095754595118943526674224510319812631 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G009082E0AtanDown * q11EdgeS002G009082E0AtanH0) + ((q11EdgeS002G009082E0AtanDown * q11EdgeS002G009082E0AtanP6) / (13 : Rat))) = N3.frac (1443507548761399401033026106272400836046592942667797127804677847082356090331402991768390637038386126632431295193854101724407095754595118943526674224510319812631) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((35980030237 : Int) * 1099511627776 - (71960060473 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G009082E0AtanUp - q11EdgeS002G009082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((1443507548761399401033026106272400836046592942667797127804677847082356090331402991768390637038386126632431295193854101724407095754595118943526674224510319812631 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1443507548781487852954309516281341414220311967845289356852726936438134765366592258907695828803860296405644866028267588026173347372927326667022894340456297095191 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G009082E0AtanDown * q11EdgeS002G009082E0AtanH0) + ((q11EdgeS002G009082E0AtanDown * q11EdgeS002G009082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G009082E0AtanUp - q11EdgeS002G009082E0AtanDown)) = N3.frac (1443507548781487852954309516281341414220311967845289356852726936438134765366592258907695828803860296405644866028267588026173347372927326667022894340456297095191) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G009082E0AtanSeries.lo = N3.frac (1443507548761398027544771393805242014146766572315965317921741739036603944658912533710509625428264625463859692125140099218273406298622519157743527416032941481961) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd3c7c51577d8284
  have hBridge52 : q11EdgeS002G009082E0AtanSeries.hi = N3.frac (1443507548781487852954309516281341414220311967845289356852726936438134765366592258907695828803860296405644866028267588026173347372927326667022894340456297095191) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f05a89fbe6281d97
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (1443507548761398027544771393805242014146766572315965317921741739036603944658912533710509625428264625463859692125140099218273406298622519157743527416032941481961 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1443507548761398027544771393805242014146766572315965317921741739036603944658912533710509625428264625463859692125140099218273406298622519157743527416032941481961 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G009082E0AtanDown * q11EdgeS002G009082E0AtanH0) - ((q11EdgeS002G009082E0AtanDown * q11EdgeS002G009082E0AtanP6) / (13 : Rat))) = q11EdgeS002G009082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (1443507548781487852954309516281341414220311967845289356852726936438134765366592258907695828803860296405644866028267588026173347372927326667022894340456297095191 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1443507548781487852954309516281341414220311967845289356852726936438134765366592258907695828803860296405644866028267588026173347372927326667022894340456297095191 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G009082E0AtanDown * q11EdgeS002G009082E0AtanH0) + ((q11EdgeS002G009082E0AtanDown * q11EdgeS002G009082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G009082E0AtanUp - q11EdgeS002G009082E0AtanDown)) = q11EdgeS002G009082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_44704a9318486aa4 : q11EdgeS002G009082E0AtanShifted.lo = N3.frac (1443507548761398027544771393805242014146766572315965317921741739036603944658912533710509625428264625463859692125140099218273406298622519157743527416032941481961) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_98f0524578396937 : q11EdgeS002G009082E0AtanShifted.hi = N3.frac (1443507548781487852954309516281341414220311967845289356852726936438134765366592258907695828803860296405644866028267588026173347372927326667022894340456297095191) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082E0AtanShifted_exact : atanS q11EdgeS002G009082E0AtanReduced = q11EdgeS002G009082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G009082E0AtanReduced q11EdgeS002G009082E0AtanRatio q11EdgeS002G009082E0AtanIndex q11EdgeS002G009082E0AtanSeries q11EdgeS002G009082E0AtanShifted
    q11EdgeS002G009082E0AtanIndex_exact q11EdgeS002G009082E0AtanRatio_exact q11EdgeS002G009082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082E0AtanSeries.lo = N3.frac (1443507548761398027544771393805242014146766572315965317921741739036603944658912533710509625428264625463859692125140099218273406298622519157743527416032941481961) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd3c7c51577d8284
  have hBridge5 : q11EdgeS002G009082E0AtanSeries.hi = N3.frac (1443507548781487852954309516281341414220311967845289356852726936438134765366592258907695828803860296405644866028267588026173347372927326667022894340456297095191) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f05a89fbe6281d97
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1443507548761398027544771393805242014146766572315965317921741739036603944658912533710509625428264625463859692125140099218273406298622519157743527416032941481961 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1443507548761398027544771393805242014146766572315965317921741739036603944658912533710509625428264625463859692125140099218273406298622519157743527416032941481961 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G009082E0AtanSeries.lo) = N3.frac (1443507548761398027544771393805242014146766572315965317921741739036603944658912533710509625428264625463859692125140099218273406298622519157743527416032941481961) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1443507548781487852954309516281341414220311967845289356852726936438134765366592258907695828803860296405644866028267588026173347372927326667022894340456297095191 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1443507548781487852954309516281341414220311967845289356852726936438134765366592258907695828803860296405644866028267588026173347372927326667022894340456297095191 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G009082E0AtanSeries.hi) = N3.frac (1443507548781487852954309516281341414220311967845289356852726936438134765366592258907695828803860296405644866028267588026173347372927326667022894340456297095191) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G009082E0AtanShifted.lo = N3.frac (1443507548761398027544771393805242014146766572315965317921741739036603944658912533710509625428264625463859692125140099218273406298622519157743527416032941481961) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44704a9318486aa4
  have hBridge17 : q11EdgeS002G009082E0AtanShifted.hi = N3.frac (1443507548781487852954309516281341414220311967845289356852726936438134765366592258907695828803860296405644866028267588026173347372927326667022894340456297095191) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98f0524578396937
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (1443507548761398027544771393805242014146766572315965317921741739036603944658912533710509625428264625463859692125140099218273406298622519157743527416032941481961 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1443507548761398027544771393805242014146766572315965317921741739036603944658912533710509625428264625463859692125140099218273406298622519157743527416032941481961 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G009082E0AtanSeries.lo) = q11EdgeS002G009082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (1443507548781487852954309516281341414220311967845289356852726936438134765366592258907695828803860296405644866028267588026173347372927326667022894340456297095191 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1443507548781487852954309516281341414220311967845289356852726936438134765366592258907695828803860296405644866028267588026173347372927326667022894340456297095191 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G009082E0AtanSeries.hi) = q11EdgeS002G009082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G009082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_aa8785c6aa4159a5 : q11EdgeS002G009082E0AtanPositive.lo = N3.frac (634220792174070972218522177847062494071388750479828460490821576403655239358895523584919916154388832963903760454388686444581690288784978403546012299889938782380380445018624901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_085278832718d3de : q11EdgeS002G009082E0AtanPositive.hi = N3.frac (634220792174454155230911848311262525044123520770862128099346036963358803935641761456029566372179540793957220616022533470664629350594809180007643443581360236248574732893482107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082E0AtanPositive_exact : atanP q11EdgeS002G009082E0AtanMagnitude = q11EdgeS002G009082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G009082E0AtanMagnitude q11EdgeS002G009082E0AtanReduced q11EdgeS002G009082E0AtanShifted q11EdgeS002G009082E0AtanPositive
    q11EdgeS002G009082E0AtanReduced_exact q11EdgeS002G009082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082E0AtanMagnitude = N3.frac (15995279219129715263) (1046847737500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1046847737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1046847737499999999 rfl
  have hInt7 : (1 : Int) * 1046847737500000000 < (15995279219129715263 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14948431481629715262 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G009082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G009082E0AtanShifted.lo = N3.frac (1443507548761398027544771393805242014146766572315965317921741739036603944658912533710509625428264625463859692125140099218273406298622519157743527416032941481961) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44704a9318486aa4
  have hBridge24 : q11EdgeS002G009082E0AtanShifted.hi = N3.frac (1443507548781487852954309516281341414220311967845289356852726936438134765366592258907695828803860296405644866028267588026173347372927326667022894340456297095191) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98f0524578396937
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1443507548781487852954309516281341414220311967845289356852726936438134765366592258907695828803860296405644866028267588026173347372927326667022894340456297095191 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (634220792174070972218522177847062494071388750479828460490821576403655239358895523584919916154388832963903760454388686444581690288784978403546012299889938782380380445018624901 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G009082E0AtanShifted.hi) = N3.frac (634220792174070972218522177847062494071388750479828460490821576403655239358895523584919916154388832963903760454388686444581690288784978403546012299889938782380380445018624901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1443507548761398027544771393805242014146766572315965317921741739036603944658912533710509625428264625463859692125140099218273406298622519157743527416032941481961 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (634220792174454155230911848311262525044123520770862128099346036963358803935641761456029566372179540793957220616022533470664629350594809180007643443581360236248574732893482107 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G009082E0AtanShifted.lo) = N3.frac (634220792174454155230911848311262525044123520770862128099346036963358803935641761456029566372179540793957220616022533470664629350594809180007643443581360236248574732893482107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G009082E0AtanPositive.lo = N3.frac (634220792174070972218522177847062494071388750479828460490821576403655239358895523584919916154388832963903760454388686444581690288784978403546012299889938782380380445018624901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa8785c6aa4159a5
  have hBridge46 : q11EdgeS002G009082E0AtanPositive.hi = N3.frac (634220792174454155230911848311262525044123520770862128099346036963358803935641761456029566372179540793957220616022533470664629350594809180007643443581360236248574732893482107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_085278832718d3de
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (634220792174070972218522177847062494071388750479828460490821576403655239358895523584919916154388832963903760454388686444581690288784978403546012299889938782380380445018624901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (634220792174070972218522177847062494071388750479828460490821576403655239358895523584919916154388832963903760454388686444581690288784978403546012299889938782380380445018624901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G009082E0AtanShifted.hi) = q11EdgeS002G009082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (634220792174454155230911848311262525044123520770862128099346036963358803935641761456029566372179540793957220616022533470664629350594809180007643443581360236248574732893482107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (634220792174454155230911848311262525044123520770862128099346036963358803935641761456029566372179540793957220616022533470664629350594809180007643443581360236248574732893482107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G009082E0AtanShifted.lo) = q11EdgeS002G009082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G009082E0AtanValue_exact : atanI q11EdgeS002G009082E0AtanArgument = q11EdgeS002G009082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G009082E0AtanArgument q11EdgeS002G009082E0AtanMagnitude q11EdgeS002G009082E0AtanPositive q11EdgeS002G009082E0AtanValue
    q11EdgeS002G009082E0AtanMagnitude_exact q11EdgeS002G009082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082E0AtanArgument = N3.frac (15995279219129715263) (1046847737500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1046847737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1046847737499999999 rfl
  have hInt7 : (0 : Int) * 1046847737500000000 ≤ (15995279219129715263 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15995279219129715263 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G009082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G009082E0AtanPositive.lo = N3.frac (634220792174070972218522177847062494071388750479828460490821576403655239358895523584919916154388832963903760454388686444581690288784978403546012299889938782380380445018624901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa8785c6aa4159a5
  have hBridge10 : q11EdgeS002G009082E0AtanPositive.hi = N3.frac (634220792174454155230911848311262525044123520770862128099346036963358803935641761456029566372179540793957220616022533470664629350594809180007643443581360236248574732893482107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_085278832718d3de
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1655251245791 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (634220792174070972218522177847062494071388750479828460490821576403655239358895523584919916154388832963903760454388686444581690288784978403546012299889938782380380445018624901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 397626381349422896624803219304234271942791347158789140430446762235143703206823589461825799373369383079425268848846926955454749206376522837808743264120791908587535535676850176 rfl
  have hInt13 : (634220792174070972218522177847062494071388750479828460490821576403655239358895523584919916154388832963903760454388686444581690288784978403546012299889938782380380445018624901 : Int) * 1099511627776 < ((1655251245791 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23658989886810562045894294677477738947490484166953297976052836838828716390458025751651061508974481945893847398370054183431511711078927248154638236631899291412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS002G009082E0AtanPositive.lo) = N3.frac (1655251245791) 1099511627776 := root129_rdn_cert (1655251245791 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1655251245793 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (634220792174454155230911848311262525044123520770862128099346036963358803935641761456029566372179540793957220616022533470664629350594809180007643443581360236248574732893482107 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 397655187801867185654911293823746218060382645701101465535925482968959762957410368593403019200334273473305359947059002849309801875351117160096717953234893923696921888300204031 rfl
  have hInt17 : (634220792174454155230911848311262525044123520770862128099346036963358803935641761456029566372179540793957220616022533470664629350594809180007643443581360236248574732893482107 : Int) * 1099511627776 ≤ (1655251245793 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23630183434366273015786220157965792829899185624640972870574116105012656639871246620073841682009591552013756300157978289576459042104332925866663547517797276303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS002G009082E0AtanPositive.hi) = N3.frac (1655251245793) 1099511627776 := root129_rup_cert (1655251245793 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G009082E0AtanValue.lo = N3.frac (1655251245791) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G009082E0AtanValue.hi = N3.frac (1655251245793) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1655251245791 : Int) * 1099511627776 = (1655251245791 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G009082E0AtanPositive.lo) = q11EdgeS002G009082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1655251245793 : Int) * 1099511627776 = (1655251245793 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G009082E0AtanPositive.hi) = q11EdgeS002G009082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G009082E0 : EV := ⟨⟨((-17253625449 : Rat) / 274877906944), ((-34507250741 : Rat) / 549755813888)⟩, ⟨((962356275107 : Rat) / 1099511627776), ((1924712550475 : Rat) / 2199023255552)⟩, ⟨((1655251245791 : Rat) / 1099511627776), ((1655251245793 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G009082E0AtU_exact : edge q11EdgeS002G009082E0U q11EdgeS002G009082Y = q11EdgeS002G009082E0 := by
  refine q11Edge082_exact q11EdgeS002G009082E0U q11EdgeS002G009082Y q11EdgeS002G009082E0LogArgument q11EdgeS002G009082E0AtanArgument q11EdgeS002G009082E0LogValue q11EdgeS002G009082E0AtanValue q11EdgeS002G009082E0
    q11EdgeS002G009082E0LogArgument_exact q11EdgeS002G009082E0AtanArgument_exact q11EdgeS002G009082E0LogValue_exact q11EdgeS002G009082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082E0U = N3.frac (751778123299096617361) (313977208394829445000) := rfl
  have hBridge5 : q11EdgeS002G009082Y = N3.frac (9840368732500000) (62795441678965889) := rfl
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
  have hInt17 : 0 < (313977208394829445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313977208394829444999 rfl
  have hInt18 : (0 : Int) * 313977208394829445000 ≤ (751778123299096617361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751778123299096617361 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G009082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62795441678965889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62795441678965888 rfl
  have hInt22 : (0 : Int) * 62795441678965889 ≤ (9840368732500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9840368732500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G009082E0LogValue.lo = N3.frac (962356275107) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G009082E0LogValue.hi = N3.frac (1924712550475) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (962356275107 : Int) * (1099511627776 : Int) = (962356275107 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082E0LogValue.lo) = N3.frac (962356275107) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1924712550475 : Int) * (2199023255552 : Int) = (1924712550475 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082E0LogValue.hi) = N3.frac (1924712550475) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G009082E0AtanValue.lo = N3.frac (1655251245791) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G009082E0AtanValue.hi = N3.frac (1655251245793) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((962356275107 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-137155352669 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082E0LogValue.lo) - (1 : Rat)) = N3.frac (-137155352669) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (345221591486763295173844664320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (751778123299096617361 : Int) * (-137155352669 : Int) * (345221591486763295173844664320000 : Int) = (-103110393629926562323252903086509 : Int) * 313977208394829445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082E0LogValue.lo) - (1 : Rat))) = N3.frac (-103110393629926562323252903086509) (345221591486763295173844664320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9840368732500000 : Int) * (1655251245791 : Int) * (2157634946792270594836529152 : Int) = (509008831359794644684609375 : Int) * 62795441678965889 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G009082Y * q11EdgeS002G009082E0AtanValue.lo) = N3.frac (509008831359794644684609375) (2157634946792270594836529152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (345221591486763295173844664320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (345221591486763295173844664320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-103110393629926562323252903086509 : Int) * 2157634946792270594836529152 + (509008831359794644684609375 : Int) * 345221591486763295173844664320000) * (345221591486763295173844664320000 : Int) = (-21668980612359419173715403086509 : Int) * 345221591486763295173844664320000 * 2157634946792270594836529152 := rfl
  have hBridge57 : ((q11EdgeS002G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082E0AtanValue.lo)) = N3.frac (-21668980612359419173715403086509) (345221591486763295173844664320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1924712550475 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-274310705077 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082E0LogValue.hi) - (1 : Rat)) = N3.frac (-274310705077) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (690443182973526590347689328640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (751778123299096617361 : Int) * (-274310705077 : Int) * (690443182973526590347689328640000 : Int) = (-206220787063639034465441589041797 : Int) * 313977208394829445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082E0LogValue.hi) - (1 : Rat))) = N3.frac (-206220787063639034465441589041797) (690443182973526590347689328640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (9840368732500000 : Int) * (1655251245793 : Int) * (2157634946792270594836529152 : Int) = (509008831360409667730390625 : Int) * 62795441678965889 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G009082Y * q11EdgeS002G009082E0AtanValue.hi) = N3.frac (509008831360409667730390625) (2157634946792270594836529152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (690443182973526590347689328640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (690443182973526590347689328640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-206220787063639034465441589041797 : Int) * 2157634946792270594836529152 + (509008831360409667730390625 : Int) * 690443182973526590347689328640000) * (690443182973526590347689328640000 : Int) = (-43337961028307940791716589041797 : Int) * 690443182973526590347689328640000 * 2157634946792270594836529152 := rfl
  have hBridge77 : ((q11EdgeS002G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082E0AtanValue.hi)) = N3.frac (-43337961028307940791716589041797) (690443182973526590347689328640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (345221591486763295173844664320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-69014501796 : Int) * 345221591486763295173844664320000 ≤ (-21668980612359419173715403086509 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 339313505344452956526171983446016 rfl
  have hInt80 : (-21668980612359419173715403086509 : Int) * 1099511627776 < ((-69014501796 : Int)+1) * 345221591486763295173844664320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5908086142310338647672680873983 rfl
  have hBridge81 : (rdn ((q11EdgeS002G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082E0AtanValue.lo))) = N3.frac (-69014501796) 1099511627776 := root129_rdn_cert (-69014501796 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (690443182973526590347689328640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-69014501482 : Int)-1) * 690443182973526590347689328640000 < (-43337961028307940791716589041797 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 525976424403601662439890802966527 rfl
  have hInt84 : (-43337961028307940791716589041797 : Int) * 1099511627776 ≤ (-69014501482 : Int) * 690443182973526590347689328640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 164466758569924927907798525673472 rfl
  have hBridge85 : (rup ((q11EdgeS002G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082E0AtanValue.hi))) = N3.frac (-69014501482) 1099511627776 := root129_rup_cert (-69014501482 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G009082E0.g.lo = N3.frac (-17253625449) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-69014501796 : Int) * 274877906944 = (-17253625449 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082E0AtanValue.lo))) = q11EdgeS002G009082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G009082E0.g.hi = N3.frac (-34507250741) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-69014501482 : Int) * 549755813888 = (-34507250741 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082E0AtanValue.hi))) = q11EdgeS002G009082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G009082E0.l.lo = N3.frac (962356275107) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (962356275107 : Int) * 1099511627776 = (962356275107 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082E0LogValue.lo) = q11EdgeS002G009082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G009082E0.l.hi = N3.frac (1924712550475) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1924712550475 : Int) * 2199023255552 = (1924712550475 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082E0LogValue.hi) = q11EdgeS002G009082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G009082E0.a.lo = N3.frac (1655251245791) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1655251245791 : Int) * 1099511627776 = (1655251245791 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G009082E0AtanValue.lo = q11EdgeS002G009082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G009082E0.a.hi = N3.frac (1655251245793) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1655251245793 : Int) * 1099511627776 = (1655251245793 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G009082E0AtanValue.hi = q11EdgeS002G009082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G009082E0_exact : edge (q11EdgeS002G009082X) q11EdgeS002G009082Y = q11EdgeS002G009082E0 := by
  rw [q11EdgeS002G009082E0U_exact]
  exact q11EdgeS002G009082E0AtU_exact

end Li2Lean.P0.Q11Data
end
