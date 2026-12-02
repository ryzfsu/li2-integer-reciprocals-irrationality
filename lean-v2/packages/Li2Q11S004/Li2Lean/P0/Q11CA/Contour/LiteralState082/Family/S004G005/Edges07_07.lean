/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G005.Coordinates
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
def q11EdgeS004G005082P07U : Rat := ((29415082181468760323 : Rat) / 27054515227831900625)
def q11EdgeS004G005082P07LogArgument : Rat := ((1134599142399392715298756445166419064329 : Rat) / 731946794212988197782518692399875390625)
def q11EdgeS004G005082P07AtanArgument : Rat := ((29415082181468760323 : Rat) / 16411949386250000000)
theorem q11EdgeS004G005082P07U_exact : q11EdgeS004G005082X - pinnedEdge 7 = q11EdgeS004G005082P07U := by
  have hBridge1 : q11EdgeS004G005082X = N3.frac (478811294502237188209) (216436121822655205000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27054515227831900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((478811294502237188209 : Int) * 32 - (36 : Int) * 216436121822655205000) * (27054515227831900625 : Int) = (29415082181468760323 : Int) * 216436121822655205000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G005082X - pinnedEdge 7) = N3.frac (29415082181468760323) (27054515227831900625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G005082P07U = N3.frac (29415082181468760323) (27054515227831900625) := rfl
  have hInt9 : (27054515227831900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (27054515227831900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29415082181468760323 : Int) * 27054515227831900625 = (29415082181468760323 : Int) * 27054515227831900625 := rfl
  have hBridge12 : (q11EdgeS004G005082X - pinnedEdge 7) = q11EdgeS004G005082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G005082P07LogArgument_exact : q11EdgeS004G005082P07U ^ 2 + q11EdgeS004G005082Y ^ 2 = q11EdgeS004G005082P07LogArgument := by
  have hBridge1 : q11EdgeS004G005082P07U = N3.frac (29415082181468760323) (27054515227831900625) := rfl
  have hInt2 : (27054515227831900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (27054515227831900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (731946794212988197782518692399875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29415082181468760323 : Int) * (29415082181468760323 : Int) * (731946794212988197782518692399875390625 : Int) = (865247059742560963609693945166419064329 : Int) * 27054515227831900625 * 27054515227831900625 := rfl
  have hBridge6 : (q11EdgeS004G005082P07U * q11EdgeS004G005082P07U) = N3.frac (865247059742560963609693945166419064329) (731946794212988197782518692399875390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P07U ^ 2) = (q11EdgeS004G005082P07U * q11EdgeS004G005082P07U) := pow_two q11EdgeS004G005082P07U
  have hBridge8 : (q11EdgeS004G005082P07U ^ 2) = N3.frac (865247059742560963609693945166419064329) (731946794212988197782518692399875390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082Y = N3.frac (26259119018000000) (43287224364531041) := rfl
  have hInt10 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1873783793185249786323247852543681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26259119018000000 : Int) * (26259119018000000 : Int) * (1873783793185249786323247852543681 : Int) = (689541331601489284324000000000000 : Int) * 43287224364531041 * 43287224364531041 := rfl
  have hBridge14 : (q11EdgeS004G005082Y * q11EdgeS004G005082Y) = N3.frac (689541331601489284324000000000000) (1873783793185249786323247852543681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G005082Y ^ 2) = (q11EdgeS004G005082Y * q11EdgeS004G005082Y) := pow_two q11EdgeS004G005082Y
  have hBridge16 : (q11EdgeS004G005082Y ^ 2) = N3.frac (689541331601489284324000000000000) (1873783793185249786323247852543681) := hBridge15.trans hBridge14
  have hInt17 : (731946794212988197782518692399875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1873783793185249786323247852543681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (731946794212988197782518692399875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((865247059742560963609693945166419064329 : Int) * 1873783793185249786323247852543681 + (689541331601489284324000000000000 : Int) * 731946794212988197782518692399875390625) * (731946794212988197782518692399875390625 : Int) = (1134599142399392715298756445166419064329 : Int) * 731946794212988197782518692399875390625 * 1873783793185249786323247852543681 := rfl
  have hBridge21 : ((q11EdgeS004G005082P07U ^ 2) + (q11EdgeS004G005082Y ^ 2)) = N3.frac (1134599142399392715298756445166419064329) (731946794212988197782518692399875390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G005082P07LogArgument = N3.frac (1134599142399392715298756445166419064329) (731946794212988197782518692399875390625) := rfl
  have hInt23 : (731946794212988197782518692399875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (731946794212988197782518692399875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1134599142399392715298756445166419064329 : Int) * 731946794212988197782518692399875390625 = (1134599142399392715298756445166419064329 : Int) * 731946794212988197782518692399875390625 := rfl
  have hBridge26 : ((q11EdgeS004G005082P07U ^ 2) + (q11EdgeS004G005082Y ^ 2)) = q11EdgeS004G005082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G005082P07AtanArgument_exact : q11EdgeS004G005082P07U / q11EdgeS004G005082Y = q11EdgeS004G005082P07AtanArgument := by
  have hBridge1 : q11EdgeS004G005082P07U = N3.frac (29415082181468760323) (27054515227831900625) := rfl
  have hBridge2 : q11EdgeS004G005082Y = N3.frac (26259119018000000) (43287224364531041) := rfl
  have hInt3 : (27054515227831900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16411949386250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (26259119018000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29415082181468760323 : Int) * 43287224364531041 * (16411949386250000000 : Int) = (29415082181468760323 : Int) * 27054515227831900625 * (26259119018000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G005082P07U / q11EdgeS004G005082Y) = N3.frac (29415082181468760323) (16411949386250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G005082P07AtanArgument = N3.frac (29415082181468760323) (16411949386250000000) := rfl
  have hInt10 : (16411949386250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (16411949386250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29415082181468760323 : Int) * 16411949386250000000 = (29415082181468760323 : Int) * 16411949386250000000 := rfl
  have hBridge13 : (q11EdgeS004G005082P07U / q11EdgeS004G005082Y) = q11EdgeS004G005082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G005082P07LogK : Int := 1
def q11EdgeS004G005082P07LogDown : Rat := ((852182808775 : Rat) / 1099511627776)
def q11EdgeS004G005082P07LogUp : Rat := ((106522851097 : Rat) / 137438953472)
def q11EdgeS004G005082P07LogY : Rat := ((-247328819001 : Rat) / 1951694436551)
theorem q11EdgeS004G005082P07LogK_exact : logRed q11EdgeS004G005082P07LogArgument = q11EdgeS004G005082P07LogK := by
  have hBridge1 : q11EdgeS004G005082P07LogArgument = N3.frac (1134599142399392715298756445166419064329) (731946794212988197782518692399875390625) := rfl
  have hInt2 : (731946794212988197782518692399875390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-78287445400024724141497565794215488356 : Int) * 1134599142399392715298756445166419064329 + (121354269345512437698762283210641167205 : Int) * 731946794212988197782518692399875390625 = 1 := rfl
  have hBridge4 : q11EdgeS004G005082P07LogArgument.num = (1134599142399392715298756445166419064329 : Int) ∧ q11EdgeS004G005082P07LogArgument.den = (731946794212988197782518692399875390625 : Nat) := N3.canonical hInt2 (-78287445400024724141497565794215488356) (121354269345512437698762283210641167205) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1134599142399392715298756445166419064329 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1134599142399392715298756445166419064329 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1134599142399392715298756445166419064329 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 129 ≤ 731946794212988197782518692399875390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (731946794212988197782518692399875390625 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 731946794212988197782518692399875390625 = 129 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (731946794212988197782518692399875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (731946794212988197782518692399875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1134599142399392715298756445166419064329 : Int) * 1 * (731946794212988197782518692399875390625 : Int) = (1134599142399392715298756445166419064329 : Int) * 731946794212988197782518692399875390625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G005082P07LogArgument / pow2z (0 : Int)) = N3.frac (1134599142399392715298756445166419064329) (731946794212988197782518692399875390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (731946794212988197782518692399875390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 731946794212988197782518692399875390624 rfl
  have hInt41 : (4 : Int) * 731946794212988197782518692399875390625 < (1134599142399392715298756445166419064329 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 476010250346225354766194565899755630486 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G005082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (129 : Int) - 129 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G005082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G005082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1134599142399392715298756445166419064329 : Int) - (Nat.log2 731946794212988197782518692399875390625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G005082P07LogArgument (0) he hBridge42
theorem q11EdgeS004G005082P07LogDown_exact : rdn (q11EdgeS004G005082P07LogArgument / pow2z q11EdgeS004G005082P07LogK) = q11EdgeS004G005082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G005082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G005082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G005082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P07LogArgument = N3.frac (1134599142399392715298756445166419064329) (731946794212988197782518692399875390625) := rfl
  have hInt10 : (731946794212988197782518692399875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1463893588425976395565037384799750781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1134599142399392715298756445166419064329 : Int) * 1 * (1463893588425976395565037384799750781250 : Int) = (1134599142399392715298756445166419064329 : Int) * 731946794212988197782518692399875390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P07LogArgument / pow2z q11EdgeS004G005082P07LogK) = N3.frac (1134599142399392715298756445166419064329) (1463893588425976395565037384799750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1463893588425976395565037384799750781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (852182808775 : Int) * 1463893588425976395565037384799750781250 ≤ (1134599142399392715298756445166419064329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 247506767548225406968600947712041733554 rfl
  have hInt18 : (1134599142399392715298756445166419064329 : Int) * 1099511627776 < ((852182808775 : Int)+1) * 1463893588425976395565037384799750781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1216386820877750988596436437087709047695 rfl
  have hBridge19 : (rdn (q11EdgeS004G005082P07LogArgument / pow2z q11EdgeS004G005082P07LogK)) = N3.frac (852182808775) 1099511627776 := root129_rdn_cert (852182808775 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G005082P07LogDown = N3.frac (852182808775) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (852182808775 : Int) * 1099511627776 = (852182808775 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G005082P07LogArgument / pow2z q11EdgeS004G005082P07LogK)) = q11EdgeS004G005082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G005082P07LogUp_exact : rup (q11EdgeS004G005082P07LogArgument / pow2z q11EdgeS004G005082P07LogK) = q11EdgeS004G005082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G005082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G005082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G005082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P07LogArgument = N3.frac (1134599142399392715298756445166419064329) (731946794212988197782518692399875390625) := rfl
  have hInt10 : (731946794212988197782518692399875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1463893588425976395565037384799750781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1134599142399392715298756445166419064329 : Int) * 1 * (1463893588425976395565037384799750781250 : Int) = (1134599142399392715298756445166419064329 : Int) * 731946794212988197782518692399875390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P07LogArgument / pow2z q11EdgeS004G005082P07LogK) = N3.frac (1134599142399392715298756445166419064329) (1463893588425976395565037384799750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1463893588425976395565037384799750781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((852182808776 : Int)-1) * 1463893588425976395565037384799750781250 < (1134599142399392715298756445166419064329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247506767548225406968600947712041733553 rfl
  have hInt18 : (1134599142399392715298756445166419064329 : Int) * 1099511627776 ≤ (852182808776 : Int) * 1463893588425976395565037384799750781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1216386820877750988596436437087709047696 rfl
  have hBridge19 : (rup (q11EdgeS004G005082P07LogArgument / pow2z q11EdgeS004G005082P07LogK)) = N3.frac (852182808776) 1099511627776 := root129_rup_cert (852182808776 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G005082P07LogUp = N3.frac (106522851097) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (852182808776 : Int) * 137438953472 = (106522851097 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G005082P07LogArgument / pow2z q11EdgeS004G005082P07LogK)) = q11EdgeS004G005082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G005082P07LogY_exact : logCoordinate q11EdgeS004G005082P07LogDown = q11EdgeS004G005082P07LogY := by
  have hBridge1 : q11EdgeS004G005082P07LogDown = N3.frac (852182808775) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((852182808775 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-247328819001 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G005082P07LogDown - (1 : Rat)) = N3.frac (-247328819001) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((852182808775 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1951694436551 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G005082P07LogDown + (1 : Rat)) = N3.frac (1951694436551) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1951694436551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1951694436551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-247328819001 : Int) * 1099511627776 * (1951694436551 : Int) = (-247328819001 : Int) * 1099511627776 * (1951694436551 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G005082P07LogDown - (1 : Rat)) / (q11EdgeS004G005082P07LogDown + (1 : Rat))) = N3.frac (-247328819001) (1951694436551) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G005082P07LogDown = ((q11EdgeS004G005082P07LogDown - (1 : Rat)) / (q11EdgeS004G005082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G005082P07LogDown = N3.frac (-247328819001) (1951694436551) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G005082P07LogY = N3.frac (-247328819001) (1951694436551) := rfl
  have hInt23 : (1951694436551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1951694436551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-247328819001 : Int) * 1951694436551 = (-247328819001 : Int) * 1951694436551 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G005082P07LogDown = q11EdgeS004G005082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G005082P07LogH0 : Rat := ((28218078849973731381713849984021771815615190594183565334641151888916023762678256665754188034545394376419190080376506514760292 : Rat) / 28066372551434749049092207579639137159480427018558586957232446251085630347035622780438641930517187037816241881314668811730035)
def q11EdgeS004G005082P07LogH1 : Rat := ((7440042552239681541139135446407795823400112102731014784072361779962774161961297016549542218843192771 : Rat) / 22104662693084379549294488496308615222405889790640156273441308311121457199986468644544961455802552105)
def q11EdgeS004G005082P07LogH2 : Rat := ((391367450815146506010161330513661408042306103699361983390154758505357146912 : Rat) / 1934367510362536392861687737047747958166741985744348370515553344193174238035)
def q11EdgeS004G005082P07LogH3 : Rat := ((14692938568281610801799482466860842877093939141861 : Rat) / 101565295533330234367439631197427897626423594378407)
def q11EdgeS004G005082P07LogH4 : Rat := ((3859160619334658525479420 : Rat) / 34282000562977128282980409)
def q11EdgeS004G005082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G005082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G005082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G005082P07LogP1 : Rat := ((61171544708429418638001 : Rat) / 3809111173664125364775601)
def q11EdgeS004G005082P07LogP2 : Rat := ((3741957882015379208090037678864078633881276001 : Rat) / 14509327933332890623919947313918271089489084911201)
def q11EdgeS004G005082P07LogP3 : Rat := ((228901343876763624828405525954512090748330622531024014980685387914001 : Rat) / 55267643153215325510333935344221370233335485306981382014730095548376406801)
def q11EdgeS004G005082P07LogP4 : Rat := ((14002248790777022621863105836246324381829948490011642698204370739144463570256220655938552001 : Rat) / 210520597076994090945661795202939192594341807529906250223250555344013878095109225186142490055262401)
def q11EdgeS004G005082P07LogP5 : Rat := ((856539187923568403977112975182444179777053767664472147506303202150678136529754374072177407478625216540617533190001 : Rat) / 801896358612421401402634502275403918842297914815959627349498464316732295629589222298246912300491058223321196608990537478001)
def q11EdgeS004G005082P07LogP6 : Rat := ((52395825228588392202254792701463387805325384115373174731145620166502525670878086845181892148411402678378480961467625708062618642171828001 : Rat) / 3054512379711148848342793470016602391082078390767547171385486261927169923896296581604711488608456800862228604019517116794656400591435725975839053601)
theorem q11EdgeS004G005082P07LogH6_exact : hsum (q11EdgeS004G005082P07LogY ^ 2) 6 0 = q11EdgeS004G005082P07LogH6 := by
  have hBridge1 : q11EdgeS004G005082P07LogY = N3.frac (-247328819001) (1951694436551) := rfl
  have hInt2 : (1951694436551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1951694436551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3809111173664125364775601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-247328819001 : Int) * (-247328819001 : Int) * (3809111173664125364775601 : Int) = (61171544708429418638001 : Int) * 1951694436551 * 1951694436551 := rfl
  have hBridge6 : (q11EdgeS004G005082P07LogY * q11EdgeS004G005082P07LogY) = N3.frac (61171544708429418638001) (3809111173664125364775601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P07LogY ^ 2) = (q11EdgeS004G005082P07LogY * q11EdgeS004G005082P07LogY) := pow_two q11EdgeS004G005082P07LogY
  have hBridge8 : (q11EdgeS004G005082P07LogY ^ 2) = N3.frac (61171544708429418638001) (3809111173664125364775601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G005082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G005082P07LogH5_exact : hsum (q11EdgeS004G005082P07LogY ^ 2) 5 1 = q11EdgeS004G005082P07LogH5 := by
  have hBridge1 : q11EdgeS004G005082P07LogY = N3.frac (-247328819001) (1951694436551) := rfl
  have hInt2 : (1951694436551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1951694436551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3809111173664125364775601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-247328819001 : Int) * (-247328819001 : Int) * (3809111173664125364775601 : Int) = (61171544708429418638001 : Int) * 1951694436551 * 1951694436551 := rfl
  have hBridge6 : (q11EdgeS004G005082P07LogY * q11EdgeS004G005082P07LogY) = N3.frac (61171544708429418638001) (3809111173664125364775601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P07LogY ^ 2) = (q11EdgeS004G005082P07LogY * q11EdgeS004G005082P07LogY) := pow_two q11EdgeS004G005082P07LogY
  have hBridge8 : (q11EdgeS004G005082P07LogY ^ 2) = N3.frac (61171544708429418638001) (3809111173664125364775601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3809111173664125364775601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (61171544708429418638001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3809111173664125364775601 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G005082P07LogY ^ 2) * q11EdgeS004G005082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G005082P07LogY ^ 2) * q11EdgeS004G005082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G005082P07LogY ^ 2) * q11EdgeS004G005082P07LogH6)) = q11EdgeS004G005082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P07LogY ^ 2) 5 0 q11EdgeS004G005082P07LogH6 q11EdgeS004G005082P07LogH5 q11EdgeS004G005082P07LogH6_exact hBridge32
theorem q11EdgeS004G005082P07LogH4_exact : hsum (q11EdgeS004G005082P07LogY ^ 2) 4 2 = q11EdgeS004G005082P07LogH4 := by
  have hBridge1 : q11EdgeS004G005082P07LogY = N3.frac (-247328819001) (1951694436551) := rfl
  have hInt2 : (1951694436551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1951694436551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3809111173664125364775601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-247328819001 : Int) * (-247328819001 : Int) * (3809111173664125364775601 : Int) = (61171544708429418638001 : Int) * 1951694436551 * 1951694436551 := rfl
  have hBridge6 : (q11EdgeS004G005082P07LogY * q11EdgeS004G005082P07LogY) = N3.frac (61171544708429418638001) (3809111173664125364775601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P07LogY ^ 2) = (q11EdgeS004G005082P07LogY * q11EdgeS004G005082P07LogY) := pow_two q11EdgeS004G005082P07LogY
  have hBridge8 : (q11EdgeS004G005082P07LogY ^ 2) = N3.frac (61171544708429418638001) (3809111173664125364775601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P07LogH4 = N3.frac (3859160619334658525479420) (34282000562977128282980409) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3809111173664125364775601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3809111173664125364775601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (61171544708429418638001 : Int) * (1 : Int) * (3809111173664125364775601 : Int) = (5561049518948128967091 : Int) * 3809111173664125364775601 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G005082P07LogY ^ 2) * q11EdgeS004G005082P07LogH5) = N3.frac (5561049518948128967091) (3809111173664125364775601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3809111173664125364775601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34282000562977128282980409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3809111173664125364775601 + (5561049518948128967091 : Int) * 9) * (34282000562977128282980409 : Int) = (3859160619334658525479420 : Int) * 9 * 3809111173664125364775601 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G005082P07LogY ^ 2) * q11EdgeS004G005082P07LogH5)) = N3.frac (3859160619334658525479420) (34282000562977128282980409) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34282000562977128282980409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34282000562977128282980409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3859160619334658525479420 : Int) * 34282000562977128282980409 = (3859160619334658525479420 : Int) * 34282000562977128282980409 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G005082P07LogY ^ 2) * q11EdgeS004G005082P07LogH5)) = q11EdgeS004G005082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P07LogY ^ 2) 4 1 q11EdgeS004G005082P07LogH5 q11EdgeS004G005082P07LogH4 q11EdgeS004G005082P07LogH5_exact hBridge32
theorem q11EdgeS004G005082P07LogH3_exact : hsum (q11EdgeS004G005082P07LogY ^ 2) 3 3 = q11EdgeS004G005082P07LogH3 := by
  have hBridge1 : q11EdgeS004G005082P07LogY = N3.frac (-247328819001) (1951694436551) := rfl
  have hInt2 : (1951694436551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1951694436551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3809111173664125364775601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-247328819001 : Int) * (-247328819001 : Int) * (3809111173664125364775601 : Int) = (61171544708429418638001 : Int) * 1951694436551 * 1951694436551 := rfl
  have hBridge6 : (q11EdgeS004G005082P07LogY * q11EdgeS004G005082P07LogY) = N3.frac (61171544708429418638001) (3809111173664125364775601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P07LogY ^ 2) = (q11EdgeS004G005082P07LogY * q11EdgeS004G005082P07LogY) := pow_two q11EdgeS004G005082P07LogY
  have hBridge8 : (q11EdgeS004G005082P07LogY ^ 2) = N3.frac (61171544708429418638001) (3809111173664125364775601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P07LogH3 = N3.frac (14692938568281610801799482466860842877093939141861) (101565295533330234367439631197427897626423594378407) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P07LogH4 = N3.frac (3859160619334658525479420) (34282000562977128282980409) := rfl
  have hInt19 : (3809111173664125364775601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34282000562977128282980409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14509327933332890623919947313918271089489084911201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (61171544708429418638001 : Int) * (3859160619334658525479420 : Int) * (14509327933332890623919947313918271089489084911201 : Int) = (26230090706960025411362164706081683943550604380 : Int) * 3809111173664125364775601 * 34282000562977128282980409 := rfl
  have hBridge23 : ((q11EdgeS004G005082P07LogY ^ 2) * q11EdgeS004G005082P07LogH4) = N3.frac (26230090706960025411362164706081683943550604380) (14509327933332890623919947313918271089489084911201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14509327933332890623919947313918271089489084911201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (101565295533330234367439631197427897626423594378407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14509327933332890623919947313918271089489084911201 + (26230090706960025411362164706081683943550604380 : Int) * 7) * (101565295533330234367439631197427897626423594378407 : Int) = (14692938568281610801799482466860842877093939141861 : Int) * 7 * 14509327933332890623919947313918271089489084911201 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G005082P07LogY ^ 2) * q11EdgeS004G005082P07LogH4)) = N3.frac (14692938568281610801799482466860842877093939141861) (101565295533330234367439631197427897626423594378407) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (101565295533330234367439631197427897626423594378407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (101565295533330234367439631197427897626423594378407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14692938568281610801799482466860842877093939141861 : Int) * 101565295533330234367439631197427897626423594378407 = (14692938568281610801799482466860842877093939141861 : Int) * 101565295533330234367439631197427897626423594378407 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G005082P07LogY ^ 2) * q11EdgeS004G005082P07LogH4)) = q11EdgeS004G005082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P07LogY ^ 2) 3 2 q11EdgeS004G005082P07LogH4 q11EdgeS004G005082P07LogH3 q11EdgeS004G005082P07LogH4_exact hBridge32
theorem q11EdgeS004G005082P07LogH2_exact : hsum (q11EdgeS004G005082P07LogY ^ 2) 2 4 = q11EdgeS004G005082P07LogH2 := by
  have hBridge1 : q11EdgeS004G005082P07LogY = N3.frac (-247328819001) (1951694436551) := rfl
  have hInt2 : (1951694436551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1951694436551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3809111173664125364775601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-247328819001 : Int) * (-247328819001 : Int) * (3809111173664125364775601 : Int) = (61171544708429418638001 : Int) * 1951694436551 * 1951694436551 := rfl
  have hBridge6 : (q11EdgeS004G005082P07LogY * q11EdgeS004G005082P07LogY) = N3.frac (61171544708429418638001) (3809111173664125364775601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P07LogY ^ 2) = (q11EdgeS004G005082P07LogY * q11EdgeS004G005082P07LogY) := pow_two q11EdgeS004G005082P07LogY
  have hBridge8 : (q11EdgeS004G005082P07LogY ^ 2) = N3.frac (61171544708429418638001) (3809111173664125364775601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P07LogH2 = N3.frac (391367450815146506010161330513661408042306103699361983390154758505357146912) (1934367510362536392861687737047747958166741985744348370515553344193174238035) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P07LogH3 = N3.frac (14692938568281610801799482466860842877093939141861) (101565295533330234367439631197427897626423594378407) := rfl
  have hInt19 : (3809111173664125364775601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (101565295533330234367439631197427897626423594378407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (386873502072507278572337547409549591633348397148869674103110668838634847607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (61171544708429418638001 : Int) * (14692938568281610801799482466860842877093939141861 : Int) * (386873502072507278572337547409549591633348397148869674103110668838634847607 : Int) = (898789748527845487564756620822363281791541310098461857408817933344459861 : Int) * 3809111173664125364775601 * 101565295533330234367439631197427897626423594378407 := rfl
  have hBridge23 : ((q11EdgeS004G005082P07LogY ^ 2) * q11EdgeS004G005082P07LogH3) = N3.frac (898789748527845487564756620822363281791541310098461857408817933344459861) (386873502072507278572337547409549591633348397148869674103110668838634847607) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (386873502072507278572337547409549591633348397148869674103110668838634847607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1934367510362536392861687737047747958166741985744348370515553344193174238035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 386873502072507278572337547409549591633348397148869674103110668838634847607 + (898789748527845487564756620822363281791541310098461857408817933344459861 : Int) * 5) * (1934367510362536392861687737047747958166741985744348370515553344193174238035 : Int) = (391367450815146506010161330513661408042306103699361983390154758505357146912 : Int) * 5 * 386873502072507278572337547409549591633348397148869674103110668838634847607 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G005082P07LogY ^ 2) * q11EdgeS004G005082P07LogH3)) = N3.frac (391367450815146506010161330513661408042306103699361983390154758505357146912) (1934367510362536392861687737047747958166741985744348370515553344193174238035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1934367510362536392861687737047747958166741985744348370515553344193174238035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1934367510362536392861687737047747958166741985744348370515553344193174238035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (391367450815146506010161330513661408042306103699361983390154758505357146912 : Int) * 1934367510362536392861687737047747958166741985744348370515553344193174238035 = (391367450815146506010161330513661408042306103699361983390154758505357146912 : Int) * 1934367510362536392861687737047747958166741985744348370515553344193174238035 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G005082P07LogY ^ 2) * q11EdgeS004G005082P07LogH3)) = q11EdgeS004G005082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P07LogY ^ 2) 2 3 q11EdgeS004G005082P07LogH3 q11EdgeS004G005082P07LogH2 q11EdgeS004G005082P07LogH3_exact hBridge32
theorem q11EdgeS004G005082P07LogH1_exact : hsum (q11EdgeS004G005082P07LogY ^ 2) 1 5 = q11EdgeS004G005082P07LogH1 := by
  have hBridge1 : q11EdgeS004G005082P07LogY = N3.frac (-247328819001) (1951694436551) := rfl
  have hInt2 : (1951694436551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1951694436551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3809111173664125364775601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-247328819001 : Int) * (-247328819001 : Int) * (3809111173664125364775601 : Int) = (61171544708429418638001 : Int) * 1951694436551 * 1951694436551 := rfl
  have hBridge6 : (q11EdgeS004G005082P07LogY * q11EdgeS004G005082P07LogY) = N3.frac (61171544708429418638001) (3809111173664125364775601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P07LogY ^ 2) = (q11EdgeS004G005082P07LogY * q11EdgeS004G005082P07LogY) := pow_two q11EdgeS004G005082P07LogY
  have hBridge8 : (q11EdgeS004G005082P07LogY ^ 2) = N3.frac (61171544708429418638001) (3809111173664125364775601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P07LogH1 = N3.frac (7440042552239681541139135446407795823400112102731014784072361779962774161961297016549542218843192771) (22104662693084379549294488496308615222405889790640156273441308311121457199986468644544961455802552105) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P07LogH2 = N3.frac (391367450815146506010161330513661408042306103699361983390154758505357146912) (1934367510362536392861687737047747958166741985744348370515553344193174238035) := rfl
  have hInt19 : (3809111173664125364775601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1934367510362536392861687737047747958166741985744348370515553344193174238035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7368220897694793183098162832102871740801963263546718757813769437040485733328822881514987151934184035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (61171544708429418638001 : Int) * (391367450815146506010161330513661408042306103699361983390154758505357146912 : Int) * (7368220897694793183098162832102871740801963263546718757813769437040485733328822881514987151934184035 : Int) = (23940551514962786013657538101641360866049613061432008752864114307429476210824711678185022303002912 : Int) * 3809111173664125364775601 * 1934367510362536392861687737047747958166741985744348370515553344193174238035 := rfl
  have hBridge23 : ((q11EdgeS004G005082P07LogY ^ 2) * q11EdgeS004G005082P07LogH2) = N3.frac (23940551514962786013657538101641360866049613061432008752864114307429476210824711678185022303002912) (7368220897694793183098162832102871740801963263546718757813769437040485733328822881514987151934184035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7368220897694793183098162832102871740801963263546718757813769437040485733328822881514987151934184035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22104662693084379549294488496308615222405889790640156273441308311121457199986468644544961455802552105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7368220897694793183098162832102871740801963263546718757813769437040485733328822881514987151934184035 + (23940551514962786013657538101641360866049613061432008752864114307429476210824711678185022303002912 : Int) * 3) * (22104662693084379549294488496308615222405889790640156273441308311121457199986468644544961455802552105 : Int) = (7440042552239681541139135446407795823400112102731014784072361779962774161961297016549542218843192771 : Int) * 3 * 7368220897694793183098162832102871740801963263546718757813769437040485733328822881514987151934184035 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G005082P07LogY ^ 2) * q11EdgeS004G005082P07LogH2)) = N3.frac (7440042552239681541139135446407795823400112102731014784072361779962774161961297016549542218843192771) (22104662693084379549294488496308615222405889790640156273441308311121457199986468644544961455802552105) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22104662693084379549294488496308615222405889790640156273441308311121457199986468644544961455802552105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22104662693084379549294488496308615222405889790640156273441308311121457199986468644544961455802552105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7440042552239681541139135446407795823400112102731014784072361779962774161961297016549542218843192771 : Int) * 22104662693084379549294488496308615222405889790640156273441308311121457199986468644544961455802552105 = (7440042552239681541139135446407795823400112102731014784072361779962774161961297016549542218843192771 : Int) * 22104662693084379549294488496308615222405889790640156273441308311121457199986468644544961455802552105 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G005082P07LogY ^ 2) * q11EdgeS004G005082P07LogH2)) = q11EdgeS004G005082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P07LogY ^ 2) 1 4 q11EdgeS004G005082P07LogH2 q11EdgeS004G005082P07LogH1 q11EdgeS004G005082P07LogH2_exact hBridge32
theorem q11EdgeS004G005082P07LogH0_exact : hsum (q11EdgeS004G005082P07LogY ^ 2) 0 6 = q11EdgeS004G005082P07LogH0 := by
  have hBridge1 : q11EdgeS004G005082P07LogY = N3.frac (-247328819001) (1951694436551) := rfl
  have hInt2 : (1951694436551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1951694436551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3809111173664125364775601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-247328819001 : Int) * (-247328819001 : Int) * (3809111173664125364775601 : Int) = (61171544708429418638001 : Int) * 1951694436551 * 1951694436551 := rfl
  have hBridge6 : (q11EdgeS004G005082P07LogY * q11EdgeS004G005082P07LogY) = N3.frac (61171544708429418638001) (3809111173664125364775601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P07LogY ^ 2) = (q11EdgeS004G005082P07LogY * q11EdgeS004G005082P07LogY) := pow_two q11EdgeS004G005082P07LogY
  have hBridge8 : (q11EdgeS004G005082P07LogY ^ 2) = N3.frac (61171544708429418638001) (3809111173664125364775601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P07LogH0 = N3.frac (28218078849973731381713849984021771815615190594183565334641151888916023762678256665754188034545394376419190080376506514760292) (28066372551434749049092207579639137159480427018558586957232446251085630347035622780438641930517187037816241881314668811730035) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P07LogH1 = N3.frac (7440042552239681541139135446407795823400112102731014784072361779962774161961297016549542218843192771) (22104662693084379549294488496308615222405889790640156273441308311121457199986468644544961455802552105) := rfl
  have hInt19 : (3809111173664125364775601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22104662693084379549294488496308615222405889790640156273441308311121457199986468644544961455802552105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28066372551434749049092207579639137159480427018558586957232446251085630347035622780438641930517187037816241881314668811730035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (61171544708429418638001 : Int) * (7440042552239681541139135446407795823400112102731014784072361779962774161961297016549542218843192771 : Int) * (28066372551434749049092207579639137159480427018558586957232446251085630347035622780438641930517187037816241881314668811730035 : Int) = (151706298538982332621642404382634656134763575624978377408705637830393415642633885315546104028207338602948199061837703030257 : Int) * 3809111173664125364775601 * 22104662693084379549294488496308615222405889790640156273441308311121457199986468644544961455802552105 := rfl
  have hBridge23 : ((q11EdgeS004G005082P07LogY ^ 2) * q11EdgeS004G005082P07LogH1) = N3.frac (151706298538982332621642404382634656134763575624978377408705637830393415642633885315546104028207338602948199061837703030257) (28066372551434749049092207579639137159480427018558586957232446251085630347035622780438641930517187037816241881314668811730035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28066372551434749049092207579639137159480427018558586957232446251085630347035622780438641930517187037816241881314668811730035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28066372551434749049092207579639137159480427018558586957232446251085630347035622780438641930517187037816241881314668811730035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28066372551434749049092207579639137159480427018558586957232446251085630347035622780438641930517187037816241881314668811730035 + (151706298538982332621642404382634656134763575624978377408705637830393415642633885315546104028207338602948199061837703030257 : Int) * 1) * (28066372551434749049092207579639137159480427018558586957232446251085630347035622780438641930517187037816241881314668811730035 : Int) = (28218078849973731381713849984021771815615190594183565334641151888916023762678256665754188034545394376419190080376506514760292 : Int) * 1 * 28066372551434749049092207579639137159480427018558586957232446251085630347035622780438641930517187037816241881314668811730035 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G005082P07LogY ^ 2) * q11EdgeS004G005082P07LogH1)) = N3.frac (28218078849973731381713849984021771815615190594183565334641151888916023762678256665754188034545394376419190080376506514760292) (28066372551434749049092207579639137159480427018558586957232446251085630347035622780438641930517187037816241881314668811730035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28066372551434749049092207579639137159480427018558586957232446251085630347035622780438641930517187037816241881314668811730035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28066372551434749049092207579639137159480427018558586957232446251085630347035622780438641930517187037816241881314668811730035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28218078849973731381713849984021771815615190594183565334641151888916023762678256665754188034545394376419190080376506514760292 : Int) * 28066372551434749049092207579639137159480427018558586957232446251085630347035622780438641930517187037816241881314668811730035 = (28218078849973731381713849984021771815615190594183565334641151888916023762678256665754188034545394376419190080376506514760292 : Int) * 28066372551434749049092207579639137159480427018558586957232446251085630347035622780438641930517187037816241881314668811730035 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G005082P07LogY ^ 2) * q11EdgeS004G005082P07LogH1)) = q11EdgeS004G005082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P07LogY ^ 2) 0 5 q11EdgeS004G005082P07LogH1 q11EdgeS004G005082P07LogH0 q11EdgeS004G005082P07LogH1_exact hBridge32
theorem q11EdgeS004G005082P07LogP0_exact : (q11EdgeS004G005082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G005082P07LogP0 := by
  have hBridge1 : q11EdgeS004G005082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G005082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G005082P07LogP1_exact : (q11EdgeS004G005082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G005082P07LogP1 := by
  have hBridge1 : q11EdgeS004G005082P07LogP1 = N3.frac (61171544708429418638001) (3809111173664125364775601) := rfl
  have hBridge2 : q11EdgeS004G005082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G005082P07LogY = N3.frac (-247328819001) (1951694436551) := rfl
  have hInt4 : (1951694436551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1951694436551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3809111173664125364775601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-247328819001 : Int) * (-247328819001 : Int) * (3809111173664125364775601 : Int) = (61171544708429418638001 : Int) * 1951694436551 * 1951694436551 := rfl
  have hBridge8 : (q11EdgeS004G005082P07LogY * q11EdgeS004G005082P07LogY) = N3.frac (61171544708429418638001) (3809111173664125364775601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P07LogY ^ 2) = (q11EdgeS004G005082P07LogY * q11EdgeS004G005082P07LogY) := pow_two q11EdgeS004G005082P07LogY
  have hBridge10 : (q11EdgeS004G005082P07LogY ^ 2) = N3.frac (61171544708429418638001) (3809111173664125364775601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3809111173664125364775601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3809111173664125364775601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (61171544708429418638001 : Int) * (3809111173664125364775601 : Int) = (61171544708429418638001 : Int) * 1 * 3809111173664125364775601 := rfl
  have hBridge15 : (q11EdgeS004G005082P07LogP0 * (q11EdgeS004G005082P07LogY ^ 2)) = N3.frac (61171544708429418638001) (3809111173664125364775601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3809111173664125364775601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3809111173664125364775601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61171544708429418638001 : Int) * 3809111173664125364775601 = (61171544708429418638001 : Int) * 3809111173664125364775601 := rfl
  have hBridge19 : (q11EdgeS004G005082P07LogP0 * (q11EdgeS004G005082P07LogY ^ 2)) = q11EdgeS004G005082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P07LogY ^ 2) 0 q11EdgeS004G005082P07LogP0 q11EdgeS004G005082P07LogP1 q11EdgeS004G005082P07LogP0_exact hBridge19
theorem q11EdgeS004G005082P07LogP2_exact : (q11EdgeS004G005082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G005082P07LogP2 := by
  have hBridge1 : q11EdgeS004G005082P07LogP2 = N3.frac (3741957882015379208090037678864078633881276001) (14509327933332890623919947313918271089489084911201) := rfl
  have hBridge2 : q11EdgeS004G005082P07LogP1 = N3.frac (61171544708429418638001) (3809111173664125364775601) := rfl
  have hBridge3 : q11EdgeS004G005082P07LogY = N3.frac (-247328819001) (1951694436551) := rfl
  have hInt4 : (1951694436551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1951694436551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3809111173664125364775601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-247328819001 : Int) * (-247328819001 : Int) * (3809111173664125364775601 : Int) = (61171544708429418638001 : Int) * 1951694436551 * 1951694436551 := rfl
  have hBridge8 : (q11EdgeS004G005082P07LogY * q11EdgeS004G005082P07LogY) = N3.frac (61171544708429418638001) (3809111173664125364775601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P07LogY ^ 2) = (q11EdgeS004G005082P07LogY * q11EdgeS004G005082P07LogY) := pow_two q11EdgeS004G005082P07LogY
  have hBridge10 : (q11EdgeS004G005082P07LogY ^ 2) = N3.frac (61171544708429418638001) (3809111173664125364775601) := hBridge9.trans hBridge8
  have hInt11 : (3809111173664125364775601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3809111173664125364775601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14509327933332890623919947313918271089489084911201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61171544708429418638001 : Int) * (61171544708429418638001 : Int) * (14509327933332890623919947313918271089489084911201 : Int) = (3741957882015379208090037678864078633881276001 : Int) * 3809111173664125364775601 * 3809111173664125364775601 := rfl
  have hBridge15 : (q11EdgeS004G005082P07LogP1 * (q11EdgeS004G005082P07LogY ^ 2)) = N3.frac (3741957882015379208090037678864078633881276001) (14509327933332890623919947313918271089489084911201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14509327933332890623919947313918271089489084911201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14509327933332890623919947313918271089489084911201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3741957882015379208090037678864078633881276001 : Int) * 14509327933332890623919947313918271089489084911201 = (3741957882015379208090037678864078633881276001 : Int) * 14509327933332890623919947313918271089489084911201 := rfl
  have hBridge19 : (q11EdgeS004G005082P07LogP1 * (q11EdgeS004G005082P07LogY ^ 2)) = q11EdgeS004G005082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P07LogY ^ 2) 1 q11EdgeS004G005082P07LogP1 q11EdgeS004G005082P07LogP2 q11EdgeS004G005082P07LogP1_exact hBridge19
theorem q11EdgeS004G005082P07LogP3_exact : (q11EdgeS004G005082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G005082P07LogP3 := by
  have hBridge1 : q11EdgeS004G005082P07LogP3 = N3.frac (228901343876763624828405525954512090748330622531024014980685387914001) (55267643153215325510333935344221370233335485306981382014730095548376406801) := rfl
  have hBridge2 : q11EdgeS004G005082P07LogP2 = N3.frac (3741957882015379208090037678864078633881276001) (14509327933332890623919947313918271089489084911201) := rfl
  have hBridge3 : q11EdgeS004G005082P07LogY = N3.frac (-247328819001) (1951694436551) := rfl
  have hInt4 : (1951694436551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1951694436551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3809111173664125364775601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-247328819001 : Int) * (-247328819001 : Int) * (3809111173664125364775601 : Int) = (61171544708429418638001 : Int) * 1951694436551 * 1951694436551 := rfl
  have hBridge8 : (q11EdgeS004G005082P07LogY * q11EdgeS004G005082P07LogY) = N3.frac (61171544708429418638001) (3809111173664125364775601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P07LogY ^ 2) = (q11EdgeS004G005082P07LogY * q11EdgeS004G005082P07LogY) := pow_two q11EdgeS004G005082P07LogY
  have hBridge10 : (q11EdgeS004G005082P07LogY ^ 2) = N3.frac (61171544708429418638001) (3809111173664125364775601) := hBridge9.trans hBridge8
  have hInt11 : (14509327933332890623919947313918271089489084911201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3809111173664125364775601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (55267643153215325510333935344221370233335485306981382014730095548376406801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3741957882015379208090037678864078633881276001 : Int) * (61171544708429418638001 : Int) * (55267643153215325510333935344221370233335485306981382014730095548376406801 : Int) = (228901343876763624828405525954512090748330622531024014980685387914001 : Int) * 14509327933332890623919947313918271089489084911201 * 3809111173664125364775601 := rfl
  have hBridge15 : (q11EdgeS004G005082P07LogP2 * (q11EdgeS004G005082P07LogY ^ 2)) = N3.frac (228901343876763624828405525954512090748330622531024014980685387914001) (55267643153215325510333935344221370233335485306981382014730095548376406801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (55267643153215325510333935344221370233335485306981382014730095548376406801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (55267643153215325510333935344221370233335485306981382014730095548376406801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (228901343876763624828405525954512090748330622531024014980685387914001 : Int) * 55267643153215325510333935344221370233335485306981382014730095548376406801 = (228901343876763624828405525954512090748330622531024014980685387914001 : Int) * 55267643153215325510333935344221370233335485306981382014730095548376406801 := rfl
  have hBridge19 : (q11EdgeS004G005082P07LogP2 * (q11EdgeS004G005082P07LogY ^ 2)) = q11EdgeS004G005082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P07LogY ^ 2) 2 q11EdgeS004G005082P07LogP2 q11EdgeS004G005082P07LogP3 q11EdgeS004G005082P07LogP2_exact hBridge19
theorem q11EdgeS004G005082P07LogP4_exact : (q11EdgeS004G005082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G005082P07LogP4 := by
  have hBridge1 : q11EdgeS004G005082P07LogP4 = N3.frac (14002248790777022621863105836246324381829948490011642698204370739144463570256220655938552001) (210520597076994090945661795202939192594341807529906250223250555344013878095109225186142490055262401) := rfl
  have hBridge2 : q11EdgeS004G005082P07LogP3 = N3.frac (228901343876763624828405525954512090748330622531024014980685387914001) (55267643153215325510333935344221370233335485306981382014730095548376406801) := rfl
  have hBridge3 : q11EdgeS004G005082P07LogY = N3.frac (-247328819001) (1951694436551) := rfl
  have hInt4 : (1951694436551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1951694436551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3809111173664125364775601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-247328819001 : Int) * (-247328819001 : Int) * (3809111173664125364775601 : Int) = (61171544708429418638001 : Int) * 1951694436551 * 1951694436551 := rfl
  have hBridge8 : (q11EdgeS004G005082P07LogY * q11EdgeS004G005082P07LogY) = N3.frac (61171544708429418638001) (3809111173664125364775601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P07LogY ^ 2) = (q11EdgeS004G005082P07LogY * q11EdgeS004G005082P07LogY) := pow_two q11EdgeS004G005082P07LogY
  have hBridge10 : (q11EdgeS004G005082P07LogY ^ 2) = N3.frac (61171544708429418638001) (3809111173664125364775601) := hBridge9.trans hBridge8
  have hInt11 : (55267643153215325510333935344221370233335485306981382014730095548376406801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3809111173664125364775601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (210520597076994090945661795202939192594341807529906250223250555344013878095109225186142490055262401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (228901343876763624828405525954512090748330622531024014980685387914001 : Int) * (61171544708429418638001 : Int) * (210520597076994090945661795202939192594341807529906250223250555344013878095109225186142490055262401 : Int) = (14002248790777022621863105836246324381829948490011642698204370739144463570256220655938552001 : Int) * 55267643153215325510333935344221370233335485306981382014730095548376406801 * 3809111173664125364775601 := rfl
  have hBridge15 : (q11EdgeS004G005082P07LogP3 * (q11EdgeS004G005082P07LogY ^ 2)) = N3.frac (14002248790777022621863105836246324381829948490011642698204370739144463570256220655938552001) (210520597076994090945661795202939192594341807529906250223250555344013878095109225186142490055262401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (210520597076994090945661795202939192594341807529906250223250555344013878095109225186142490055262401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (210520597076994090945661795202939192594341807529906250223250555344013878095109225186142490055262401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14002248790777022621863105836246324381829948490011642698204370739144463570256220655938552001 : Int) * 210520597076994090945661795202939192594341807529906250223250555344013878095109225186142490055262401 = (14002248790777022621863105836246324381829948490011642698204370739144463570256220655938552001 : Int) * 210520597076994090945661795202939192594341807529906250223250555344013878095109225186142490055262401 := rfl
  have hBridge19 : (q11EdgeS004G005082P07LogP3 * (q11EdgeS004G005082P07LogY ^ 2)) = q11EdgeS004G005082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P07LogY ^ 2) 3 q11EdgeS004G005082P07LogP3 q11EdgeS004G005082P07LogP4 q11EdgeS004G005082P07LogP3_exact hBridge19
theorem q11EdgeS004G005082P07LogP5_exact : (q11EdgeS004G005082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G005082P07LogP5 := by
  have hBridge1 : q11EdgeS004G005082P07LogP5 = N3.frac (856539187923568403977112975182444179777053767664472147506303202150678136529754374072177407478625216540617533190001) (801896358612421401402634502275403918842297914815959627349498464316732295629589222298246912300491058223321196608990537478001) := rfl
  have hBridge2 : q11EdgeS004G005082P07LogP4 = N3.frac (14002248790777022621863105836246324381829948490011642698204370739144463570256220655938552001) (210520597076994090945661795202939192594341807529906250223250555344013878095109225186142490055262401) := rfl
  have hBridge3 : q11EdgeS004G005082P07LogY = N3.frac (-247328819001) (1951694436551) := rfl
  have hInt4 : (1951694436551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1951694436551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3809111173664125364775601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-247328819001 : Int) * (-247328819001 : Int) * (3809111173664125364775601 : Int) = (61171544708429418638001 : Int) * 1951694436551 * 1951694436551 := rfl
  have hBridge8 : (q11EdgeS004G005082P07LogY * q11EdgeS004G005082P07LogY) = N3.frac (61171544708429418638001) (3809111173664125364775601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P07LogY ^ 2) = (q11EdgeS004G005082P07LogY * q11EdgeS004G005082P07LogY) := pow_two q11EdgeS004G005082P07LogY
  have hBridge10 : (q11EdgeS004G005082P07LogY ^ 2) = N3.frac (61171544708429418638001) (3809111173664125364775601) := hBridge9.trans hBridge8
  have hInt11 : (210520597076994090945661795202939192594341807529906250223250555344013878095109225186142490055262401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3809111173664125364775601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (801896358612421401402634502275403918842297914815959627349498464316732295629589222298246912300491058223321196608990537478001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14002248790777022621863105836246324381829948490011642698204370739144463570256220655938552001 : Int) * (61171544708429418638001 : Int) * (801896358612421401402634502275403918842297914815959627349498464316732295629589222298246912300491058223321196608990537478001 : Int) = (856539187923568403977112975182444179777053767664472147506303202150678136529754374072177407478625216540617533190001 : Int) * 210520597076994090945661795202939192594341807529906250223250555344013878095109225186142490055262401 * 3809111173664125364775601 := rfl
  have hBridge15 : (q11EdgeS004G005082P07LogP4 * (q11EdgeS004G005082P07LogY ^ 2)) = N3.frac (856539187923568403977112975182444179777053767664472147506303202150678136529754374072177407478625216540617533190001) (801896358612421401402634502275403918842297914815959627349498464316732295629589222298246912300491058223321196608990537478001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (801896358612421401402634502275403918842297914815959627349498464316732295629589222298246912300491058223321196608990537478001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (801896358612421401402634502275403918842297914815959627349498464316732295629589222298246912300491058223321196608990537478001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (856539187923568403977112975182444179777053767664472147506303202150678136529754374072177407478625216540617533190001 : Int) * 801896358612421401402634502275403918842297914815959627349498464316732295629589222298246912300491058223321196608990537478001 = (856539187923568403977112975182444179777053767664472147506303202150678136529754374072177407478625216540617533190001 : Int) * 801896358612421401402634502275403918842297914815959627349498464316732295629589222298246912300491058223321196608990537478001 := rfl
  have hBridge19 : (q11EdgeS004G005082P07LogP4 * (q11EdgeS004G005082P07LogY ^ 2)) = q11EdgeS004G005082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P07LogY ^ 2) 4 q11EdgeS004G005082P07LogP4 q11EdgeS004G005082P07LogP5 q11EdgeS004G005082P07LogP4_exact hBridge19
theorem q11EdgeS004G005082P07LogP6_exact : (q11EdgeS004G005082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G005082P07LogP6 := by
  have hBridge1 : q11EdgeS004G005082P07LogP6 = N3.frac (52395825228588392202254792701463387805325384115373174731145620166502525670878086845181892148411402678378480961467625708062618642171828001) (3054512379711148848342793470016602391082078390767547171385486261927169923896296581604711488608456800862228604019517116794656400591435725975839053601) := rfl
  have hBridge2 : q11EdgeS004G005082P07LogP5 = N3.frac (856539187923568403977112975182444179777053767664472147506303202150678136529754374072177407478625216540617533190001) (801896358612421401402634502275403918842297914815959627349498464316732295629589222298246912300491058223321196608990537478001) := rfl
  have hBridge3 : q11EdgeS004G005082P07LogY = N3.frac (-247328819001) (1951694436551) := rfl
  have hInt4 : (1951694436551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1951694436551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3809111173664125364775601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-247328819001 : Int) * (-247328819001 : Int) * (3809111173664125364775601 : Int) = (61171544708429418638001 : Int) * 1951694436551 * 1951694436551 := rfl
  have hBridge8 : (q11EdgeS004G005082P07LogY * q11EdgeS004G005082P07LogY) = N3.frac (61171544708429418638001) (3809111173664125364775601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P07LogY ^ 2) = (q11EdgeS004G005082P07LogY * q11EdgeS004G005082P07LogY) := pow_two q11EdgeS004G005082P07LogY
  have hBridge10 : (q11EdgeS004G005082P07LogY ^ 2) = N3.frac (61171544708429418638001) (3809111173664125364775601) := hBridge9.trans hBridge8
  have hInt11 : (801896358612421401402634502275403918842297914815959627349498464316732295629589222298246912300491058223321196608990537478001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3809111173664125364775601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3054512379711148848342793470016602391082078390767547171385486261927169923896296581604711488608456800862228604019517116794656400591435725975839053601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (856539187923568403977112975182444179777053767664472147506303202150678136529754374072177407478625216540617533190001 : Int) * (61171544708429418638001 : Int) * (3054512379711148848342793470016602391082078390767547171385486261927169923896296581604711488608456800862228604019517116794656400591435725975839053601 : Int) = (52395825228588392202254792701463387805325384115373174731145620166502525670878086845181892148411402678378480961467625708062618642171828001 : Int) * 801896358612421401402634502275403918842297914815959627349498464316732295629589222298246912300491058223321196608990537478001 * 3809111173664125364775601 := rfl
  have hBridge15 : (q11EdgeS004G005082P07LogP5 * (q11EdgeS004G005082P07LogY ^ 2)) = N3.frac (52395825228588392202254792701463387805325384115373174731145620166502525670878086845181892148411402678378480961467625708062618642171828001) (3054512379711148848342793470016602391082078390767547171385486261927169923896296581604711488608456800862228604019517116794656400591435725975839053601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3054512379711148848342793470016602391082078390767547171385486261927169923896296581604711488608456800862228604019517116794656400591435725975839053601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3054512379711148848342793470016602391082078390767547171385486261927169923896296581604711488608456800862228604019517116794656400591435725975839053601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52395825228588392202254792701463387805325384115373174731145620166502525670878086845181892148411402678378480961467625708062618642171828001 : Int) * 3054512379711148848342793470016602391082078390767547171385486261927169923896296581604711488608456800862228604019517116794656400591435725975839053601 = (52395825228588392202254792701463387805325384115373174731145620166502525670878086845181892148411402678378480961467625708062618642171828001 : Int) * 3054512379711148848342793470016602391082078390767547171385486261927169923896296581604711488608456800862228604019517116794656400591435725975839053601 := rfl
  have hBridge19 : (q11EdgeS004G005082P07LogP5 * (q11EdgeS004G005082P07LogY ^ 2)) = q11EdgeS004G005082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P07LogY ^ 2) 5 q11EdgeS004G005082P07LogP5 q11EdgeS004G005082P07LogP6 q11EdgeS004G005082P07LogP5_exact hBridge19
def q11EdgeS004G005082P07LogPositive : QI := ⟨((481945482863 : Rat) / 1099511627776), ((481945482875 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G005082P07LogPositive_exact : logPos q11EdgeS004G005082P07LogArgument q11EdgeS004G005082P07LogK = q11EdgeS004G005082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G005082P07LogArgument q11EdgeS004G005082P07LogK q11EdgeS004G005082P07LogDown q11EdgeS004G005082P07LogUp q11EdgeS004G005082P07LogY q11EdgeS004G005082P07LogH0 q11EdgeS004G005082P07LogP6 q11EdgeS004G005082P07LogPositive
    q11EdgeS004G005082P07LogDown_exact q11EdgeS004G005082P07LogUp_exact q11EdgeS004G005082P07LogY_exact q11EdgeS004G005082P07LogH0_exact q11EdgeS004G005082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P07LogDown = N3.frac (852182808775) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G005082P07LogUp = N3.frac (106522851097) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G005082P07LogY = N3.frac (-247328819001) (1951694436551) := rfl
  have hBridge7 : q11EdgeS004G005082P07LogH0 = N3.frac (28218078849973731381713849984021771815615190594183565334641151888916023762678256665754188034545394376419190080376506514760292) (28066372551434749049092207579639137159480427018558586957232446251085630347035622780438641930517187037816241881314668811730035) := rfl
  have hBridge8 : q11EdgeS004G005082P07LogP6 = N3.frac (52395825228588392202254792701463387805325384115373174731145620166502525670878086845181892148411402678378480961467625708062618642171828001) (3054512379711148848342793470016602391082078390767547171385486261927169923896296581604711488608456800862228604019517116794656400591435725975839053601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (852182808775 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 852182808774 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G005082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1951694436551 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1951694436550 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-247328819001 : Int) * 1 < (0 : Int) * 1951694436551 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247328819000 rfl
  have hBridge16 : q11EdgeS004G005082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G005082P07LogY) = N3.frac (247328819001) (1951694436551) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-247328819001) (1951694436551))
  have hInt18 : (1951694436551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (28066372551434749049092207579639137159480427018558586957232446251085630347035622780438641930517187037816241881314668811730035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54776983162802894812010099110188537258379958637898578191678516720347961592210356395593575247208384247792250928028760761640623358848509285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-247328819001 : Int) * (28218078849973731381713849984021771815615190594183565334641151888916023762678256665754188034545394376419190080376506514760292 : Int) * (54776983162802894812010099110188537258379958637898578191678516720347961592210356395593575247208384247792250928028760761640623358848509285 : Int) = (-6979144116441099242512498443872987543427612619934944674020319450819860499288065521882539327553797781043545125892455621721845594969908292 : Int) * 1951694436551 * 28066372551434749049092207579639137159480427018558586957232446251085630347035622780438641930517187037816241881314668811730035 := rfl
  have hBridge22 : (q11EdgeS004G005082P07LogY * q11EdgeS004G005082P07LogH0) = N3.frac (-6979144116441099242512498443872987543427612619934944674020319450819860499288065521882539327553797781043545125892455621721845594969908292) (54776983162802894812010099110188537258379958637898578191678516720347961592210356395593575247208384247792250928028760761640623358848509285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (54776983162802894812010099110188537258379958637898578191678516720347961592210356395593575247208384247792250928028760761640623358848509285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54776983162802894812010099110188537258379958637898578191678516720347961592210356395593575247208384247792250928028760761640623358848509285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6979144116441099242512498443872987543427612619934944674020319450819860499288065521882539327553797781043545125892455621721845594969908292 : Int) * (54776983162802894812010099110188537258379958637898578191678516720347961592210356395593575247208384247792250928028760761640623358848509285 : Int) = (-13958288232882198485024996887745975086855225239869889348040638901639720998576131043765078655107595562087090251784911243443691189939816584 : Int) * 1 * 54776983162802894812010099110188537258379958637898578191678516720347961592210356395593575247208384247792250928028760761640623358848509285 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G005082P07LogY * q11EdgeS004G005082P07LogH0)) = N3.frac (-13958288232882198485024996887745975086855225239869889348040638901639720998576131043765078655107595562087090251784911243443691189939816584) (54776983162802894812010099110188537258379958637898578191678516720347961592210356395593575247208384247792250928028760761640623358848509285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1951694436551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3054512379711148848342793470016602391082078390767547171385486261927169923896296581604711488608456800862228604019517116794656400591435725975839053601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5961474817858404815699280851565414916278336332063080777073510439991099108016816107390594780166598551012431266300026753069646982919947892364546836357264782570151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (247328819001 : Int) * (52395825228588392202254792701463387805325384115373174731145620166502525670878086845181892148411402678378480961467625708062618642171828001 : Int) * (5961474817858404815699280851565414916278336332063080777073510439991099108016816107390594780166598551012431266300026753069646982919947892364546836357264782570151 : Int) = (12958997574369567905721075408145014070331592551781932434650261927534798654861962438069151312097146842725197933892150854070633872523804433200632647001 : Int) * 1951694436551 * 3054512379711148848342793470016602391082078390767547171385486261927169923896296581604711488608456800862228604019517116794656400591435725975839053601 := rfl
  have hBridge32 : ((-q11EdgeS004G005082P07LogY) * q11EdgeS004G005082P07LogP6) = N3.frac (12958997574369567905721075408145014070331592551781932434650261927534798654861962438069151312097146842725197933892150854070633872523804433200632647001) (5961474817858404815699280851565414916278336332063080777073510439991099108016816107390594780166598551012431266300026753069646982919947892364546836357264782570151) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1951694436551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1951694436551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3809111173664125364775601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-247328819001 : Int) * (-247328819001 : Int) * (3809111173664125364775601 : Int) = (61171544708429418638001 : Int) * 1951694436551 * 1951694436551 := rfl
  have hBridge37 : (q11EdgeS004G005082P07LogY * q11EdgeS004G005082P07LogY) = N3.frac (61171544708429418638001) (3809111173664125364775601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G005082P07LogY ^ 2) = (q11EdgeS004G005082P07LogY * q11EdgeS004G005082P07LogY) := pow_two q11EdgeS004G005082P07LogY
  have hBridge39 : (q11EdgeS004G005082P07LogY ^ 2) = N3.frac (61171544708429418638001) (3809111173664125364775601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3809111173664125364775601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3809111173664125364775601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3809111173664125364775601 - (61171544708429418638001 : Int) * 1) * (3809111173664125364775601 : Int) = (3747939628955695946137600 : Int) * 1 * 3809111173664125364775601 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G005082P07LogY ^ 2)) = N3.frac (3747939628955695946137600) (3809111173664125364775601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5961474817858404815699280851565414916278336332063080777073510439991099108016816107390594780166598551012431266300026753069646982919947892364546836357264782570151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3809111173664125364775601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5865737884300225307696758806953923414252420115744188787831112231370820940702054210023069358650979910388235010323427306197496935435753312335531980171297528217600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3747939628955695946137600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (12958997574369567905721075408145014070331592551781932434650261927534798654861962438069151312097146842725197933892150854070633872523804433200632647001 : Int) * 3809111173664125364775601 * (5865737884300225307696758806953923414252420115744188787831112231370820940702054210023069358650979910388235010323427306197496935435753312335531980171297528217600 : Int) = (12958997574369567905721075408145014070331592551781932434650261927534798654861962438069151312097146842725197933892150854070633872523804433200632647001 : Int) * 5961474817858404815699280851565414916278336332063080777073510439991099108016816107390594780166598551012431266300026753069646982919947892364546836357264782570151 * (3747939628955695946137600 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G005082P07LogY) * q11EdgeS004G005082P07LogP6) / ((1 : Rat) - (q11EdgeS004G005082P07LogY ^ 2))) = N3.frac (12958997574369567905721075408145014070331592551781932434650261927534798654861962438069151312097146842725197933892150854070633872523804433200632647001) (5865737884300225307696758806953923414252420115744188787831112231370820940702054210023069358650979910388235010323427306197496935435753312335531980171297528217600) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5865737884300225307696758806953923414252420115744188787831112231370820940702054210023069358650979910388235010323427306197496935435753312335531980171297528217600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2932868942150112653848379403476961707126210057872094393915556115685410470351027105011534679325489955194117505161713653098748467717876656167765990085648764108800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (12958997574369567905721075408145014070331592551781932434650261927534798654861962438069151312097146842725197933892150854070633872523804433200632647001 : Int) * (2932868942150112653848379403476961707126210057872094393915556115685410470351027105011534679325489955194117505161713653098748467717876656167765990085648764108800 : Int) = (12958997574369567905721075408145014070331592551781932434650261927534798654861962438069151312097146842725197933892150854070633872523804433200632647001 : Int) * 1 * 5865737884300225307696758806953923414252420115744188787831112231370820940702054210023069358650979910388235010323427306197496935435753312335531980171297528217600 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G005082P07LogY) * q11EdgeS004G005082P07LogP6) / ((1 : Rat) - (q11EdgeS004G005082P07LogY ^ 2)))) = N3.frac (12958997574369567905721075408145014070331592551781932434650261927534798654861962438069151312097146842725197933892150854070633872523804433200632647001) (2932868942150112653848379403476961707126210057872094393915556115685410470351027105011534679325489955194117505161713653098748467717876656167765990085648764108800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G005082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G005082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G005082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G005082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((106522851097 : Int) * 1099511627776 - (852182808775 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G005082P07LogUp - q11EdgeS004G005082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (852182808775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (852182808775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (852182808775 : Int) = (1 : Int) * 1099511627776 * (852182808775 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G005082P07LogUp - q11EdgeS004G005082P07LogDown) / q11EdgeS004G005082P07LogDown) = N3.frac (1) (852182808775) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (54776983162802894812010099110188537258379958637898578191678516720347961592210356395593575247208384247792250928028760761640623358848509285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2932868942150112653848379403476961707126210057872094393915556115685410470351027105011534679325489955194117505161713653098748467717876656167765990085648764108800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (20530082595050788576938655824338731949883470405104660757408892809797873292457189735080742755278429686358822536131995571691239274025136593174361930599541348761600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-13958288232882198485024996887745975086855225239869889348040638901639720998576131043765078655107595562087090251784911243443691189939816584 : Int) * 2932868942150112653848379403476961707126210057872094393915556115685410470351027105011534679325489955194117505161713653098748467717876656167765990085648764108800 - (12958997574369567905721075408145014070331592551781932434650261927534798654861962438069151312097146842725197933892150854070633872523804433200632647001 : Int) * 54776983162802894812010099110188537258379958637898578191678516720347961592210356395593575247208384247792250928028760761640623358848509285) * (20530082595050788576938655824338731949883470405104660757408892809797873292457189735080742755278429686358822536131995571691239274025136593174361930599541348761600 : Int) = (-5231482162131229366717830160811060464991647660037575815273313977471654126019201504346438380497465248146947631630495903904795851512941641790110766337213151124847 : Int) * 54776983162802894812010099110188537258379958637898578191678516720347961592210356395593575247208384247792250928028760761640623358848509285 * 2932868942150112653848379403476961707126210057872094393915556115685410470351027105011534679325489955194117505161713653098748467717876656167765990085648764108800 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G005082P07LogY * q11EdgeS004G005082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G005082P07LogY) * q11EdgeS004G005082P07LogP6) / ((1 : Rat) - (q11EdgeS004G005082P07LogY ^ 2))))) = N3.frac (-5231482162131229366717830160811060464991647660037575815273313977471654126019201504346438380497465248146947631630495903904795851512941641790110766337213151124847) (20530082595050788576938655824338731949883470405104660757408892809797873292457189735080742755278429686358822536131995571691239274025136593174361930599541348761600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G005082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (20530082595050788576938655824338731949883470405104660757408892809797873292457189735080742755278429686358822536131995571691239274025136593174361930599541348761600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (391580249691978236712239376532339705465001495458691802166154724307973352288383288098921637635773271300484133455886756357025895576956493247496832477560832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5231482162131229366717830160811060464991647660037575815273313977471654126019201504346438380497465248146947631630495903904795851512941641790110766337213151124847 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 20530082595050788576938655824338731949883470405104660757408892809797873292457189735080742755278429686358822536131995571691239274025136593174361930599541348761600) * (391580249691978236712239376532339705465001495458691802166154724307973352288383288098921637635773271300484133455886756357025895576956493247496832477560832000000000000000000000 : Int) = (171640142541714289535631032550118860188167603320486087163189235394251979374207907127823394223504470164556810343244821233133266539137913096727237984808387480235256064197533069 : Int) * 20530082595050788576938655824338731949883470405104660757408892809797873292457189735080742755278429686358822536131995571691239274025136593174361930599541348761600 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G005082P07LogY * q11EdgeS004G005082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G005082P07LogY) * q11EdgeS004G005082P07LogP6) / ((1 : Rat) - (q11EdgeS004G005082P07LogY ^ 2))))) + ((q11EdgeS004G005082P07LogK : Rat) * L2.lo)) = N3.frac (171640142541714289535631032550118860188167603320486087163189235394251979374207907127823394223504470164556810343244821233133266539137913096727237984808387480235256064197533069) (391580249691978236712239376532339705465001495458691802166154724307973352288383288098921637635773271300484133455886756357025895576956493247496832477560832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (54776983162802894812010099110188537258379958637898578191678516720347961592210356395593575247208384247792250928028760761640623358848509285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2932868942150112653848379403476961707126210057872094393915556115685410470351027105011534679325489955194117505161713653098748467717876656167765990085648764108800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (20530082595050788576938655824338731949883470405104660757408892809797873292457189735080742755278429686358822536131995571691239274025136593174361930599541348761600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-13958288232882198485024996887745975086855225239869889348040638901639720998576131043765078655107595562087090251784911243443691189939816584 : Int) * 2932868942150112653848379403476961707126210057872094393915556115685410470351027105011534679325489955194117505161713653098748467717876656167765990085648764108800 + (12958997574369567905721075408145014070331592551781932434650261927534798654861962438069151312097146842725197933892150854070633872523804433200632647001 : Int) * 54776983162802894812010099110188537258379958637898578191678516720347961592210356395593575247208384247792250928028760761640623358848509285) * (20530082595050788576938655824338731949883470405104660757408892809797873292457189735080742755278429686358822536131995571691239274025136593174361930599541348761600 : Int) = (-5231482161949803400676656210130965409277617463052933519548366923386550459033714323178370906364497129777587575832343132830305739555952767574777504272404294066833 : Int) * 54776983162802894812010099110188537258379958637898578191678516720347961592210356395593575247208384247792250928028760761640623358848509285 * 2932868942150112653848379403476961707126210057872094393915556115685410470351027105011534679325489955194117505161713653098748467717876656167765990085648764108800 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G005082P07LogY * q11EdgeS004G005082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082P07LogY) * q11EdgeS004G005082P07LogP6) / ((1 : Rat) - (q11EdgeS004G005082P07LogY ^ 2))))) = N3.frac (-5231482161949803400676656210130965409277617463052933519548366923386550459033714323178370906364497129777587575832343132830305739555952767574777504272404294066833) (20530082595050788576938655824338731949883470405104660757408892809797873292457189735080742755278429686358822536131995571691239274025136593174361930599541348761600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (20530082595050788576938655824338731949883470405104660757408892809797873292457189735080742755278429686358822536131995571691239274025136593174361930599541348761600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (852182808775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (20530082595050788576938655824338731949883470405104660757408892809797873292457189735080742755278429686358822536131995571691239274025136593174361930599541348761600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5231482161949803400676656210130965409277617463052933519548366923386550459033714323178370906364497129777587575832343132830305739555952767574777504272404294066833 : Int) * 852182808775 + (1 : Int) * 20530082595050788576938655824338731949883470405104660757408892809797873292457189735080742755278429686358822536131995571691239274025136593174361930599541348761600) * (20530082595050788576938655824338731949883470405104660757408892809797873292457189735080742755278429686358822536131995571691239274025136593174361930599541348761600 : Int) = (-5231482161925712228707859427855206157442739667938046410500906356397939074850962715085821011291567456132073322966677158769443359808762543842931563065627734106769 : Int) * 20530082595050788576938655824338731949883470405104660757408892809797873292457189735080742755278429686358822536131995571691239274025136593174361930599541348761600 * 852182808775 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G005082P07LogY * q11EdgeS004G005082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082P07LogY) * q11EdgeS004G005082P07LogP6) / ((1 : Rat) - (q11EdgeS004G005082P07LogY ^ 2))))) + ((q11EdgeS004G005082P07LogUp - q11EdgeS004G005082P07LogDown) / q11EdgeS004G005082P07LogDown)) = N3.frac (-5231482161925712228707859427855206157442739667938046410500906356397939074850962715085821011291567456132073322966677158769443359808762543842931563065627734106769) (20530082595050788576938655824338731949883470405104660757408892809797873292457189735080742755278429686358822536131995571691239274025136593174361930599541348761600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G005082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (20530082595050788576938655824338731949883470405104660757408892809797873292457189735080742755278429686358822536131995571691239274025136593174361930599541348761600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (391580249691978236712239376532339705465001495458691802166154724307973352288383288098921637635773271300484133455886756357025895576956493247496832477560832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5231482161925712228707859427855206157442739667938046410500906356397939074850962715085821011291567456132073322966677158769443359808762543842931563065627734106769 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 20530082595050788576938655824338731949883470405104660757408892809797873292457189735080742755278429686358822536131995571691239274025136593174361930599541348761600) * (391580249691978236712239376532339705465001495458691802166154724307973352288383288098921637635773271300484133455886756357025895576956493247496832477560832000000000000000000000 : Int) = (171640142545634217858051168344775710929093328264102346484827172777499730837633499208329056044838450376767561903820252576625990275716112359706181667395258696270190335639937651 : Int) * 20530082595050788576938655824338731949883470405104660757408892809797873292457189735080742755278429686358822536131995571691239274025136593174361930599541348761600 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G005082P07LogY * q11EdgeS004G005082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082P07LogY) * q11EdgeS004G005082P07LogP6) / ((1 : Rat) - (q11EdgeS004G005082P07LogY ^ 2))))) + ((q11EdgeS004G005082P07LogUp - q11EdgeS004G005082P07LogDown) / q11EdgeS004G005082P07LogDown)) + ((q11EdgeS004G005082P07LogK : Rat) * L2.hi)) = N3.frac (171640142545634217858051168344775710929093328264102346484827172777499730837633499208329056044838450376767561903820252576625990275716112359706181667395258696270190335639937651) (391580249691978236712239376532339705465001495458691802166154724307973352288383288098921637635773271300484133455886756357025895576956493247496832477560832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (391580249691978236712239376532339705465001495458691802166154724307973352288383288098921637635773271300484133455886756357025895576956493247496832477560832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (481945482863 : Int) * 391580249691978236712239376532339705465001495458691802166154724307973352288383288098921637635773271300484133455886756357025895576956493247496832477560832000000000000000000000 ≤ (171640142541714289535631032550118860188167603320486087163189235394251979374207907127823394223504470164556810343244821233133266539137913096727237984808387480235256064197533069 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 330386158873519845600298382292577505759998039092106393279966166083623988308903122567292590543359458060150977390805410752287726630134480492132287155183406570004739899778924544 rfl
  have hInt115 : (171640142541714289535631032550118860188167603320486087163189235394251979374207907127823394223504470164556810343244821233133266539137913096727237984808387480235256064197533069 : Int) * 1099511627776 < ((481945482863 : Int)+1) * 391580249691978236712239376532339705465001495458691802166154724307973352288383288098921637635773271300484133455886756357025895576956493247496832477560832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61194090818458391111940994239762199705003456366585408886188558224349363979480165531629047092413813240333156065081345604738168946822012755364545322377425429995260100221075455 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G005082P07LogY * q11EdgeS004G005082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G005082P07LogY) * q11EdgeS004G005082P07LogP6) / ((1 : Rat) - (q11EdgeS004G005082P07LogY ^ 2))))) + ((q11EdgeS004G005082P07LogK : Rat) * L2.lo))) = N3.frac (481945482863) 1099511627776 := root129_rdn_cert (481945482863 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (391580249691978236712239376532339705465001495458691802166154724307973352288383288098921637635773271300484133455886756357025895576956493247496832477560832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((481945482875 : Int)-1) * 391580249691978236712239376532339705465001495458691802166154724307973352288383288098921637635773271300484133455886756357025895576956493247496832477560832000000000000000000000 < (171640142545634217858051168344775710929093328264102346484827172777499730837633499208329056044838450376767561903820252576625990275716112359706181667395258696270190335639937651 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 333010182811167705107782481941956239513340695680758640222161363738875990630041619838256043418670833691450293093066351641971779236474918023789767171465387844811633286159794175 rfl
  have hInt119 : (171640142545634217858051168344775710929093328264102346484827172777499730837633499208329056044838450376767561903820252576625990275716112359706181667395258696270190335639937651 : Int) * 1099511627776 ≤ (481945482875 : Int) * 391580249691978236712239376532339705465001495458691802166154724307973352288383288098921637635773271300484133455886756357025895576956493247496832477560832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58570066880810531604456894590383465951660799777933161943993360569097361658341668260665594217102437609033840362820404715054116340481575223707065306095444155188366713840205824 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G005082P07LogY * q11EdgeS004G005082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082P07LogY) * q11EdgeS004G005082P07LogP6) / ((1 : Rat) - (q11EdgeS004G005082P07LogY ^ 2))))) + ((q11EdgeS004G005082P07LogUp - q11EdgeS004G005082P07LogDown) / q11EdgeS004G005082P07LogDown)) + ((q11EdgeS004G005082P07LogK : Rat) * L2.hi))) = N3.frac (481945482875) 1099511627776 := root129_rup_cert (481945482875 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G005082P07LogPositive.lo = N3.frac (481945482863) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G005082P07LogPositive.hi = N3.frac (481945482875) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (481945482863 : Int) * 1099511627776 = (481945482863 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G005082P07LogY * q11EdgeS004G005082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G005082P07LogY) * q11EdgeS004G005082P07LogP6) / ((1 : Rat) - (q11EdgeS004G005082P07LogY ^ 2))))) + ((q11EdgeS004G005082P07LogK : Rat) * L2.lo))) = q11EdgeS004G005082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (481945482875 : Int) * 1099511627776 = (481945482875 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G005082P07LogY * q11EdgeS004G005082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082P07LogY) * q11EdgeS004G005082P07LogP6) / ((1 : Rat) - (q11EdgeS004G005082P07LogY ^ 2))))) + ((q11EdgeS004G005082P07LogUp - q11EdgeS004G005082P07LogDown) / q11EdgeS004G005082P07LogDown)) + ((q11EdgeS004G005082P07LogK : Rat) * L2.hi))) = q11EdgeS004G005082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G005082P07LogValue : QI := ⟨((481945482863 : Rat) / 1099511627776), ((481945482875 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G005082P07LogValue_exact : logI q11EdgeS004G005082P07LogArgument = q11EdgeS004G005082P07LogValue := by
  refine q11LogI082_exact q11EdgeS004G005082P07LogArgument q11EdgeS004G005082P07LogK q11EdgeS004G005082P07LogPositive q11EdgeS004G005082P07LogValue q11EdgeS004G005082P07LogK_exact q11EdgeS004G005082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P07LogArgument = N3.frac (1134599142399392715298756445166419064329) (731946794212988197782518692399875390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (731946794212988197782518692399875390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 731946794212988197782518692399875390624 rfl
  have hInt7 : (0 : Int) * 731946794212988197782518692399875390625 < (1134599142399392715298756445166419064329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134599142399392715298756445166419064328 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G005082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G005082P07LogPositive.lo = N3.frac (481945482863) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G005082P07LogPositive.hi = N3.frac (481945482875) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G005082P07LogValue.lo = N3.frac (481945482863) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G005082P07LogValue.hi = N3.frac (481945482875) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (481945482863 : Int) * 1099511627776 = (481945482863 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G005082P07LogPositive.lo = q11EdgeS004G005082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (481945482875 : Int) * 1099511627776 = (481945482875 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G005082P07LogPositive.hi = q11EdgeS004G005082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G005082P07AtanMagnitude : Rat := ((29415082181468760323 : Rat) / 16411949386250000000)
def q11EdgeS004G005082P07AtanReduced : Rat := ((16411949386250000000 : Rat) / 29415082181468760323)
def q11EdgeS004G005082P07AtanRatio : Rat := ((3408816591031239677 : Rat) / 75242113749187520646)
def q11EdgeS004G005082P07AtanDown : Rat := ((1556655447 : Rat) / 34359738368)
def q11EdgeS004G005082P07AtanUp : Rat := ((49812974305 : Rat) / 1099511627776)
def q11EdgeS004G005082P07AtanIndex : Nat := 2
theorem q11EdgeS004G005082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G005082P07AtanArgument = q11EdgeS004G005082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS004G005082P07AtanArgument = N3.frac (29415082181468760323) (16411949386250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (16411949386250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16411949386249999999 rfl
  have hInt5 : (0 : Int) * 16411949386250000000 ≤ (29415082181468760323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29415082181468760323 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G005082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G005082P07AtanMagnitude = N3.frac (29415082181468760323) (16411949386250000000) := rfl
  have hInt8 : (16411949386250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16411949386250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29415082181468760323 : Int) * 16411949386250000000 = (29415082181468760323 : Int) * 16411949386250000000 := rfl
  have hBridge11 : q11EdgeS004G005082P07AtanArgument = q11EdgeS004G005082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G005082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS004G005082P07AtanMagnitude = q11EdgeS004G005082P07AtanReduced := by
  have hBridge1 : q11EdgeS004G005082P07AtanMagnitude = N3.frac (29415082181468760323) (16411949386250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (16411949386250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16411949386249999999 rfl
  have hInt5 : (1 : Int) * 16411949386250000000 < (29415082181468760323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13003132795218760322 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G005082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (16411949386250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29415082181468760323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29415082181468760323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 16411949386250000000 * (29415082181468760323 : Int) = (16411949386250000000 : Int) * 1 * (29415082181468760323 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G005082P07AtanMagnitude) = N3.frac (16411949386250000000) (29415082181468760323) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G005082P07AtanReduced = N3.frac (16411949386250000000) (29415082181468760323) := rfl
  have hInt14 : (29415082181468760323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29415082181468760323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (16411949386250000000 : Int) * 29415082181468760323 = (16411949386250000000 : Int) * 29415082181468760323 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G005082P07AtanMagnitude) = q11EdgeS004G005082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G005082P07AtanIndex_exact : atIdx q11EdgeS004G005082P07AtanReduced = q11EdgeS004G005082P07AtanIndex := by
  have hBridge1 : q11EdgeS004G005082P07AtanReduced = N3.frac (16411949386250000000) (29415082181468760323) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (29415082181468760323 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29415082181468760322 rfl
  have hInt12 : (1 : Int) * 29415082181468760323 ≤ (16411949386250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101880512908531239677 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G005082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (29415082181468760323 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29415082181468760322 rfl
  have hInt24 : (3 : Int) * 29415082181468760323 ≤ (16411949386250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43050348545593719031 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G005082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (29415082181468760323 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29415082181468760322 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (16411949386250000000 : Int) * 8 < (5 : Int) * 29415082181468760323 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15779815817343801614 rfl
  have hBridge37 : q11EdgeS004G005082P07AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G005082P07AtanIndex]
theorem q11EdgeS004G005082P07AtanRatio_exact : (q11EdgeS004G005082P07AtanReduced - (q11EdgeS004G005082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS004G005082P07AtanReduced * ((q11EdgeS004G005082P07AtanIndex : Rat) / 4)) = q11EdgeS004G005082P07AtanRatio := by
  have hBridge1 : q11EdgeS004G005082P07AtanReduced = N3.frac (16411949386250000000) (29415082181468760323) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G005082P07AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G005082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G005082P07AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G005082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29415082181468760323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58830164362937520646 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((16411949386250000000 : Int) * 2 - (1 : Int) * 29415082181468760323) * (58830164362937520646 : Int) = (3408816591031239677 : Int) * 29415082181468760323 * 2 := rfl
  have hBridge16 : (q11EdgeS004G005082P07AtanReduced - ((q11EdgeS004G005082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (3408816591031239677) (58830164362937520646) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29415082181468760323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29415082181468760323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16411949386250000000 : Int) * (1 : Int) * (29415082181468760323 : Int) = (8205974693125000000 : Int) * 29415082181468760323 * 2 := rfl
  have hBridge22 : (q11EdgeS004G005082P07AtanReduced * ((q11EdgeS004G005082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (8205974693125000000) (29415082181468760323) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (29415082181468760323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29415082181468760323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 29415082181468760323 + (8205974693125000000 : Int) * 1) * (29415082181468760323 : Int) = (37621056874593760323 : Int) * 1 * 29415082181468760323 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G005082P07AtanReduced * ((q11EdgeS004G005082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (37621056874593760323) (29415082181468760323) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (58830164362937520646 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (29415082181468760323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (75242113749187520646 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37621056874593760323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3408816591031239677 : Int) * 29415082181468760323 * (75242113749187520646 : Int) = (3408816591031239677 : Int) * 58830164362937520646 * (37621056874593760323 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G005082P07AtanReduced - ((q11EdgeS004G005082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G005082P07AtanReduced * ((q11EdgeS004G005082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3408816591031239677) (75242113749187520646) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G005082P07AtanRatio = N3.frac (3408816591031239677) (75242113749187520646) := rfl
  have hInt35 : (75242113749187520646 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (75242113749187520646 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3408816591031239677 : Int) * 75242113749187520646 = (3408816591031239677 : Int) * 75242113749187520646 := rfl
  have hBridge38 : ((q11EdgeS004G005082P07AtanReduced - ((q11EdgeS004G005082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G005082P07AtanReduced * ((q11EdgeS004G005082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G005082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G005082P07AtanDown_exact : rdn q11EdgeS004G005082P07AtanRatio = q11EdgeS004G005082P07AtanDown := by
  have hBridge1 : q11EdgeS004G005082P07AtanRatio = N3.frac (3408816591031239677) (75242113749187520646) := rfl
  have hInt2 : 0 < (75242113749187520646 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (49812974304 : Int) * 75242113749187520646 ≤ (3408816591031239677 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27670552908798987968 rfl
  have hInt4 : (3408816591031239677 : Int) * 1099511627776 < ((49812974304 : Int)+1) * 75242113749187520646 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47571560840388532677 rfl
  have hBridge5 : (rdn q11EdgeS004G005082P07AtanRatio) = N3.frac (49812974304) 1099511627776 := root129_rdn_cert (49812974304 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G005082P07AtanDown = N3.frac (1556655447) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49812974304 : Int) * 34359738368 = (1556655447 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G005082P07AtanRatio) = q11EdgeS004G005082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G005082P07AtanUp_exact : rup q11EdgeS004G005082P07AtanRatio = q11EdgeS004G005082P07AtanUp := by
  have hBridge1 : q11EdgeS004G005082P07AtanRatio = N3.frac (3408816591031239677) (75242113749187520646) := rfl
  have hInt2 : 0 < (75242113749187520646 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((49812974305 : Int)-1) * 75242113749187520646 < (3408816591031239677 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27670552908798987967 rfl
  have hInt4 : (3408816591031239677 : Int) * 1099511627776 ≤ (49812974305 : Int) * 75242113749187520646 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47571560840388532678 rfl
  have hBridge5 : (rup q11EdgeS004G005082P07AtanRatio) = N3.frac (49812974305) 1099511627776 := root129_rup_cert (49812974305 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G005082P07AtanUp = N3.frac (49812974305) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49812974305 : Int) * 1099511627776 = (49812974305 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G005082P07AtanRatio) = q11EdgeS004G005082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G005082P07AtanH0 : Rat := ((882393589991401501546084179806169847876950878804638538669420383769361088675237954132211935910014113660363373 : Rat) / (385 * 2 ^ 350))
def q11EdgeS004G005082P07AtanH1 : Rat := ((747007794465870395545217034768009497256600610722023311803838861445572670857834360696489 : Rat) / (1155 * 2 ^ 280))
def q11EdgeS004G005082P07AtanH2 : Rat := ((126518389152535659613142791559455611501749505161081976826347655373 : Rat) / (385 * 2 ^ 210))
def q11EdgeS004G005082P07AtanH3 : Rat := ((15307327851461549059687442809967722198247655 : Rat) / (77 * 2 ^ 140))
def q11EdgeS004G005082P07AtanH4 : Rat := ((12964699242265451409383 : Rat) / (99 * 2 ^ 70))
def q11EdgeS004G005082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G005082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G005082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G005082P07AtanP1 : Rat := ((2423176180674769809 : Rat) / (1 * 2 ^ 70))
def q11EdgeS004G005082P07AtanP2 : Rat := ((5871782802589564656759213535137896481 : Rat) / (1 * 2 ^ 140))
def q11EdgeS004G005082P07AtanP3 : Rat := ((14228364225330777153021647482714308844160235777146142129 : Rat) / (1 * 2 ^ 210))
def q11EdgeS004G005082P07AtanP4 : Rat := ((34477833280786562428799152665836255781108880418705333046627156109472183361 : Rat) / (1 * 2 ^ 280))
def q11EdgeS004G005082P07AtanP5 : Rat := ((83545864367277850719159244843885295132858504155769174525887391632768461315169269237314948049 : Rat) / (1 * 2 ^ 350))
def q11EdgeS004G005082P07AtanP6 : Rat := ((202446348528672686246110532912188262102105377995398435762607192909776543721721018666729005876206855987868652641 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS004G005082P07AtanH6_exact : hsum (-q11EdgeS004G005082P07AtanDown ^ 2) 6 0 = q11EdgeS004G005082P07AtanH6 := by
  have hBridge1 : q11EdgeS004G005082P07AtanDown = N3.frac (1556655447) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1556655447 : Int) * (1556655447 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2423176180674769809 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G005082P07AtanDown * q11EdgeS004G005082P07AtanDown) = N3.frac (2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P07AtanDown ^ 2) = (q11EdgeS004G005082P07AtanDown * q11EdgeS004G005082P07AtanDown) := pow_two q11EdgeS004G005082P07AtanDown
  have hBridge8 : (q11EdgeS004G005082P07AtanDown ^ 2) = N3.frac (2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P07AtanDown ^ 2)) = N3.frac (-2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G005082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G005082P07AtanH5_exact : hsum (-q11EdgeS004G005082P07AtanDown ^ 2) 5 1 = q11EdgeS004G005082P07AtanH5 := by
  have hBridge1 : q11EdgeS004G005082P07AtanDown = N3.frac (1556655447) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1556655447 : Int) * (1556655447 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2423176180674769809 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G005082P07AtanDown * q11EdgeS004G005082P07AtanDown) = N3.frac (2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P07AtanDown ^ 2) = (q11EdgeS004G005082P07AtanDown * q11EdgeS004G005082P07AtanDown) := pow_two q11EdgeS004G005082P07AtanDown
  have hBridge8 : (q11EdgeS004G005082P07AtanDown ^ 2) = N3.frac (2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P07AtanDown ^ 2)) = N3.frac (-2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2423176180674769809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P07AtanDown ^ 2)) * q11EdgeS004G005082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G005082P07AtanDown ^ 2)) * q11EdgeS004G005082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G005082P07AtanDown ^ 2)) * q11EdgeS004G005082P07AtanH6)) = q11EdgeS004G005082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P07AtanDown ^ 2) 5 0 q11EdgeS004G005082P07AtanH6 q11EdgeS004G005082P07AtanH5 q11EdgeS004G005082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_60f6af358dd661dd : q11EdgeS004G005082P07AtanH4 = N3.frac (12964699242265451409383) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS004G005082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P07AtanH4_exact : hsum (-q11EdgeS004G005082P07AtanDown ^ 2) 4 2 = q11EdgeS004G005082P07AtanH4 := by
  have hBridge1 : q11EdgeS004G005082P07AtanDown = N3.frac (1556655447) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1556655447 : Int) * (1556655447 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2423176180674769809 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G005082P07AtanDown * q11EdgeS004G005082P07AtanDown) = N3.frac (2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P07AtanDown ^ 2) = (q11EdgeS004G005082P07AtanDown * q11EdgeS004G005082P07AtanDown) := pow_two q11EdgeS004G005082P07AtanDown
  have hBridge8 : (q11EdgeS004G005082P07AtanDown ^ 2) = N3.frac (2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P07AtanDown ^ 2)) = N3.frac (-2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P07AtanH4 = N3.frac (12964699242265451409383) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_60f6af358dd661dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2423176180674769809 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-2423176180674769809 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P07AtanDown ^ 2)) * q11EdgeS004G005082P07AtanH5) = N3.frac (-2423176180674769809) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-2423176180674769809 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12964699242265451409383 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G005082P07AtanDown ^ 2)) * q11EdgeS004G005082P07AtanH5)) = N3.frac (12964699242265451409383) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12964699242265451409383 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12964699242265451409383 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G005082P07AtanDown ^ 2)) * q11EdgeS004G005082P07AtanH5)) = q11EdgeS004G005082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P07AtanDown ^ 2) 4 1 q11EdgeS004G005082P07AtanH5 q11EdgeS004G005082P07AtanH4 q11EdgeS004G005082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4cb22888fbc48925 : q11EdgeS004G005082P07AtanH3 = N3.frac (15307327851461549059687442809967722198247655) (((77 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS004G005082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P07AtanH3_exact : hsum (-q11EdgeS004G005082P07AtanDown ^ 2) 3 3 = q11EdgeS004G005082P07AtanH3 := by
  have hBridge1 : q11EdgeS004G005082P07AtanDown = N3.frac (1556655447) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1556655447 : Int) * (1556655447 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2423176180674769809 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G005082P07AtanDown * q11EdgeS004G005082P07AtanDown) = N3.frac (2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P07AtanDown ^ 2) = (q11EdgeS004G005082P07AtanDown * q11EdgeS004G005082P07AtanDown) := pow_two q11EdgeS004G005082P07AtanDown
  have hBridge8 : (q11EdgeS004G005082P07AtanDown ^ 2) = N3.frac (2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P07AtanDown ^ 2)) = N3.frac (-2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P07AtanH3 = N3.frac (15307327851461549059687442809967722198247655) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_4cb22888fbc48925
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P07AtanH4 = N3.frac (12964699242265451409383) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_60f6af358dd661dd
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2423176180674769809 : Int) * (12964699242265451409383 : Int) * (((11 * 2 ^ 140 : Nat) : Int) : Int) = (-3490638932607764302623357496860905301983 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P07AtanDown ^ 2)) * q11EdgeS004G005082P07AtanH4) = N3.frac (-3490638932607764302623357496860905301983) (((11 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 140 : Nat) : Int) + (-3490638932607764302623357496860905301983 : Int) * 7) * (((77 * 2 ^ 140 : Nat) : Int) : Int) = (15307327851461549059687442809967722198247655 : Int) * 7 * ((11 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G005082P07AtanDown ^ 2)) * q11EdgeS004G005082P07AtanH4)) = N3.frac (15307327851461549059687442809967722198247655) (((77 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15307327851461549059687442809967722198247655 : Int) * ((77 * 2 ^ 140 : Nat) : Int) = (15307327851461549059687442809967722198247655 : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G005082P07AtanDown ^ 2)) * q11EdgeS004G005082P07AtanH4)) = q11EdgeS004G005082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P07AtanDown ^ 2) 3 2 q11EdgeS004G005082P07AtanH4 q11EdgeS004G005082P07AtanH3 q11EdgeS004G005082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e2230a267b008ba9 : q11EdgeS004G005082P07AtanH2 = N3.frac (126518389152535659613142791559455611501749505161081976826347655373) (((385 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS004G005082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P07AtanH2_exact : hsum (-q11EdgeS004G005082P07AtanDown ^ 2) 2 4 = q11EdgeS004G005082P07AtanH2 := by
  have hBridge1 : q11EdgeS004G005082P07AtanDown = N3.frac (1556655447) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1556655447 : Int) * (1556655447 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2423176180674769809 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G005082P07AtanDown * q11EdgeS004G005082P07AtanDown) = N3.frac (2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P07AtanDown ^ 2) = (q11EdgeS004G005082P07AtanDown * q11EdgeS004G005082P07AtanDown) := pow_two q11EdgeS004G005082P07AtanDown
  have hBridge8 : (q11EdgeS004G005082P07AtanDown ^ 2) = N3.frac (2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P07AtanDown ^ 2)) = N3.frac (-2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P07AtanH2 = N3.frac (126518389152535659613142791559455611501749505161081976826347655373) (((385 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_e2230a267b008ba9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P07AtanH3 = N3.frac (15307327851461549059687442809967722198247655) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_4cb22888fbc48925
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2423176180674769809 : Int) * (15307327851461549059687442809967722198247655 : Int) * (((77 * 2 ^ 210 : Nat) : Int) : Int) = (-37092352239441126557967099492075476384231298540734530299047895 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P07AtanDown ^ 2)) * q11EdgeS004G005082P07AtanH3) = N3.frac (-37092352239441126557967099492075476384231298540734530299047895) (((77 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 210 : Nat) : Int) + (-37092352239441126557967099492075476384231298540734530299047895 : Int) * 5) * (((385 * 2 ^ 210 : Nat) : Int) : Int) = (126518389152535659613142791559455611501749505161081976826347655373 : Int) * 5 * ((77 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G005082P07AtanDown ^ 2)) * q11EdgeS004G005082P07AtanH3)) = N3.frac (126518389152535659613142791559455611501749505161081976826347655373) (((385 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (126518389152535659613142791559455611501749505161081976826347655373 : Int) * ((385 * 2 ^ 210 : Nat) : Int) = (126518389152535659613142791559455611501749505161081976826347655373 : Int) * ((385 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G005082P07AtanDown ^ 2)) * q11EdgeS004G005082P07AtanH3)) = q11EdgeS004G005082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P07AtanDown ^ 2) 2 3 q11EdgeS004G005082P07AtanH3 q11EdgeS004G005082P07AtanH2 q11EdgeS004G005082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c3e4a2278167e5bf : q11EdgeS004G005082P07AtanH1 = N3.frac (747007794465870395545217034768009497256600610722023311803838861445572670857834360696489) (((1155 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS004G005082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P07AtanH1_exact : hsum (-q11EdgeS004G005082P07AtanDown ^ 2) 1 5 = q11EdgeS004G005082P07AtanH1 := by
  have hBridge1 : q11EdgeS004G005082P07AtanDown = N3.frac (1556655447) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1556655447 : Int) * (1556655447 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2423176180674769809 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G005082P07AtanDown * q11EdgeS004G005082P07AtanDown) = N3.frac (2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P07AtanDown ^ 2) = (q11EdgeS004G005082P07AtanDown * q11EdgeS004G005082P07AtanDown) := pow_two q11EdgeS004G005082P07AtanDown
  have hBridge8 : (q11EdgeS004G005082P07AtanDown ^ 2) = N3.frac (2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P07AtanDown ^ 2)) = N3.frac (-2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P07AtanH1 = N3.frac (747007794465870395545217034768009497256600610722023311803838861445572670857834360696489) (((1155 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_c3e4a2278167e5bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P07AtanH2 = N3.frac (126518389152535659613142791559455611501749505161081976826347655373) (((385 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_e2230a267b008ba9
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2423176180674769809 : Int) * (126518389152535659613142791559455611501749505161081976826347655373 : Int) * (((385 * 2 ^ 280 : Nat) : Int) : Int) = (-306576347011765586258599786348427266908674104350134626036305434635159648723637033757 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((385 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P07AtanDown ^ 2)) * q11EdgeS004G005082P07AtanH2) = N3.frac (-306576347011765586258599786348427266908674104350134626036305434635159648723637033757) (((385 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 280 : Nat) : Int) + (-306576347011765586258599786348427266908674104350134626036305434635159648723637033757 : Int) * 3) * (((1155 * 2 ^ 280 : Nat) : Int) : Int) = (747007794465870395545217034768009497256600610722023311803838861445572670857834360696489 : Int) * 3 * ((385 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G005082P07AtanDown ^ 2)) * q11EdgeS004G005082P07AtanH2)) = N3.frac (747007794465870395545217034768009497256600610722023311803838861445572670857834360696489) (((1155 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (747007794465870395545217034768009497256600610722023311803838861445572670857834360696489 : Int) * ((1155 * 2 ^ 280 : Nat) : Int) = (747007794465870395545217034768009497256600610722023311803838861445572670857834360696489 : Int) * ((1155 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G005082P07AtanDown ^ 2)) * q11EdgeS004G005082P07AtanH2)) = q11EdgeS004G005082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P07AtanDown ^ 2) 1 4 q11EdgeS004G005082P07AtanH2 q11EdgeS004G005082P07AtanH1 q11EdgeS004G005082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2632eaf8ea91fe2e : q11EdgeS004G005082P07AtanH0 = N3.frac (882393589991401501546084179806169847876950878804638538669420383769361088675237954132211935910014113660363373) (((385 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS004G005082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P07AtanH0_exact : hsum (-q11EdgeS004G005082P07AtanDown ^ 2) 0 6 = q11EdgeS004G005082P07AtanH0 := by
  have hBridge1 : q11EdgeS004G005082P07AtanDown = N3.frac (1556655447) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1556655447 : Int) * (1556655447 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2423176180674769809 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G005082P07AtanDown * q11EdgeS004G005082P07AtanDown) = N3.frac (2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P07AtanDown ^ 2) = (q11EdgeS004G005082P07AtanDown * q11EdgeS004G005082P07AtanDown) := pow_two q11EdgeS004G005082P07AtanDown
  have hBridge8 : (q11EdgeS004G005082P07AtanDown ^ 2) = N3.frac (2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P07AtanDown ^ 2)) = N3.frac (-2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P07AtanH0 = N3.frac (882393589991401501546084179806169847876950878804638538669420383769361088675237954132211935910014113660363373) (((385 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_2632eaf8ea91fe2e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P07AtanH1 = N3.frac (747007794465870395545217034768009497256600610722023311803838861445572670857834360696489) (((1155 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_c3e4a2278167e5bf
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2423176180674769809 : Int) * (747007794465870395545217034768009497256600610722023311803838861445572670857834360696489 : Int) * (((385 * 2 ^ 350 : Nat) : Int) : Int) = (-603377164776030424081864885133624329726642025149693969551319394604218618828696974745207037384275663166867 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1155 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P07AtanDown ^ 2)) * q11EdgeS004G005082P07AtanH1) = N3.frac (-603377164776030424081864885133624329726642025149693969551319394604218618828696974745207037384275663166867) (((385 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 350 : Nat) : Int) + (-603377164776030424081864885133624329726642025149693969551319394604218618828696974745207037384275663166867 : Int) * 1) * (((385 * 2 ^ 350 : Nat) : Int) : Int) = (882393589991401501546084179806169847876950878804638538669420383769361088675237954132211935910014113660363373 : Int) * 1 * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G005082P07AtanDown ^ 2)) * q11EdgeS004G005082P07AtanH1)) = N3.frac (882393589991401501546084179806169847876950878804638538669420383769361088675237954132211935910014113660363373) (((385 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (882393589991401501546084179806169847876950878804638538669420383769361088675237954132211935910014113660363373 : Int) * ((385 * 2 ^ 350 : Nat) : Int) = (882393589991401501546084179806169847876950878804638538669420383769361088675237954132211935910014113660363373 : Int) * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G005082P07AtanDown ^ 2)) * q11EdgeS004G005082P07AtanH1)) = q11EdgeS004G005082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P07AtanDown ^ 2) 0 5 q11EdgeS004G005082P07AtanH1 q11EdgeS004G005082P07AtanH0 q11EdgeS004G005082P07AtanH1_exact hBridge33
theorem q11EdgeS004G005082P07AtanP0_exact : (q11EdgeS004G005082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G005082P07AtanP0 := by
  have hBridge1 : q11EdgeS004G005082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G005082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_629a79ebdc3146b2 : q11EdgeS004G005082P07AtanP1 = N3.frac (2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS004G005082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P07AtanP1_exact : (q11EdgeS004G005082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G005082P07AtanP1 := by
  have hBridge1 : q11EdgeS004G005082P07AtanP1 = N3.frac (2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_629a79ebdc3146b2
  have hBridge2 : q11EdgeS004G005082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G005082P07AtanDown = N3.frac (1556655447) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1556655447 : Int) * (1556655447 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2423176180674769809 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G005082P07AtanDown * q11EdgeS004G005082P07AtanDown) = N3.frac (2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P07AtanDown ^ 2) = (q11EdgeS004G005082P07AtanDown * q11EdgeS004G005082P07AtanDown) := pow_two q11EdgeS004G005082P07AtanDown
  have hBridge10 : (q11EdgeS004G005082P07AtanDown ^ 2) = N3.frac (2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2423176180674769809 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2423176180674769809 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P07AtanP0 * (q11EdgeS004G005082P07AtanDown ^ 2)) = N3.frac (2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2423176180674769809 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (2423176180674769809 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P07AtanP0 * (q11EdgeS004G005082P07AtanDown ^ 2)) = q11EdgeS004G005082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P07AtanDown ^ 2) 0 q11EdgeS004G005082P07AtanP0 q11EdgeS004G005082P07AtanP1 q11EdgeS004G005082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_513b784418ea23cc : q11EdgeS004G005082P07AtanP2 = N3.frac (5871782802589564656759213535137896481) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS004G005082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P07AtanP2_exact : (q11EdgeS004G005082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G005082P07AtanP2 := by
  have hBridge1 : q11EdgeS004G005082P07AtanP2 = N3.frac (5871782802589564656759213535137896481) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_513b784418ea23cc
  have hBridge2 : q11EdgeS004G005082P07AtanP1 = N3.frac (2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_629a79ebdc3146b2
  have hBridge3 : q11EdgeS004G005082P07AtanDown = N3.frac (1556655447) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1556655447 : Int) * (1556655447 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2423176180674769809 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G005082P07AtanDown * q11EdgeS004G005082P07AtanDown) = N3.frac (2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P07AtanDown ^ 2) = (q11EdgeS004G005082P07AtanDown * q11EdgeS004G005082P07AtanDown) := pow_two q11EdgeS004G005082P07AtanDown
  have hBridge10 : (q11EdgeS004G005082P07AtanDown ^ 2) = N3.frac (2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2423176180674769809 : Int) * (2423176180674769809 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (5871782802589564656759213535137896481 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P07AtanP1 * (q11EdgeS004G005082P07AtanDown ^ 2)) = N3.frac (5871782802589564656759213535137896481) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5871782802589564656759213535137896481 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (5871782802589564656759213535137896481 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P07AtanP1 * (q11EdgeS004G005082P07AtanDown ^ 2)) = q11EdgeS004G005082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P07AtanDown ^ 2) 1 q11EdgeS004G005082P07AtanP1 q11EdgeS004G005082P07AtanP2 q11EdgeS004G005082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fe4fbe5f9f9e757a : q11EdgeS004G005082P07AtanP3 = N3.frac (14228364225330777153021647482714308844160235777146142129) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS004G005082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P07AtanP3_exact : (q11EdgeS004G005082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G005082P07AtanP3 := by
  have hBridge1 : q11EdgeS004G005082P07AtanP3 = N3.frac (14228364225330777153021647482714308844160235777146142129) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_fe4fbe5f9f9e757a
  have hBridge2 : q11EdgeS004G005082P07AtanP2 = N3.frac (5871782802589564656759213535137896481) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_513b784418ea23cc
  have hBridge3 : q11EdgeS004G005082P07AtanDown = N3.frac (1556655447) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1556655447 : Int) * (1556655447 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2423176180674769809 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G005082P07AtanDown * q11EdgeS004G005082P07AtanDown) = N3.frac (2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P07AtanDown ^ 2) = (q11EdgeS004G005082P07AtanDown * q11EdgeS004G005082P07AtanDown) := pow_two q11EdgeS004G005082P07AtanDown
  have hBridge10 : (q11EdgeS004G005082P07AtanDown ^ 2) = N3.frac (2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5871782802589564656759213535137896481 : Int) * (2423176180674769809 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (14228364225330777153021647482714308844160235777146142129 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P07AtanP2 * (q11EdgeS004G005082P07AtanDown ^ 2)) = N3.frac (14228364225330777153021647482714308844160235777146142129) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14228364225330777153021647482714308844160235777146142129 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (14228364225330777153021647482714308844160235777146142129 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P07AtanP2 * (q11EdgeS004G005082P07AtanDown ^ 2)) = q11EdgeS004G005082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P07AtanDown ^ 2) 2 q11EdgeS004G005082P07AtanP2 q11EdgeS004G005082P07AtanP3 q11EdgeS004G005082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_094f44bc9c035ca3 : q11EdgeS004G005082P07AtanP4 = N3.frac (34477833280786562428799152665836255781108880418705333046627156109472183361) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS004G005082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P07AtanP4_exact : (q11EdgeS004G005082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G005082P07AtanP4 := by
  have hBridge1 : q11EdgeS004G005082P07AtanP4 = N3.frac (34477833280786562428799152665836255781108880418705333046627156109472183361) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_094f44bc9c035ca3
  have hBridge2 : q11EdgeS004G005082P07AtanP3 = N3.frac (14228364225330777153021647482714308844160235777146142129) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_fe4fbe5f9f9e757a
  have hBridge3 : q11EdgeS004G005082P07AtanDown = N3.frac (1556655447) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1556655447 : Int) * (1556655447 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2423176180674769809 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G005082P07AtanDown * q11EdgeS004G005082P07AtanDown) = N3.frac (2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P07AtanDown ^ 2) = (q11EdgeS004G005082P07AtanDown * q11EdgeS004G005082P07AtanDown) := pow_two q11EdgeS004G005082P07AtanDown
  have hBridge10 : (q11EdgeS004G005082P07AtanDown ^ 2) = N3.frac (2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14228364225330777153021647482714308844160235777146142129 : Int) * (2423176180674769809 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (34477833280786562428799152665836255781108880418705333046627156109472183361 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P07AtanP3 * (q11EdgeS004G005082P07AtanDown ^ 2)) = N3.frac (34477833280786562428799152665836255781108880418705333046627156109472183361) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34477833280786562428799152665836255781108880418705333046627156109472183361 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (34477833280786562428799152665836255781108880418705333046627156109472183361 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P07AtanP3 * (q11EdgeS004G005082P07AtanDown ^ 2)) = q11EdgeS004G005082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P07AtanDown ^ 2) 3 q11EdgeS004G005082P07AtanP3 q11EdgeS004G005082P07AtanP4 q11EdgeS004G005082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0fc7ad567cfbce14 : q11EdgeS004G005082P07AtanP5 = N3.frac (83545864367277850719159244843885295132858504155769174525887391632768461315169269237314948049) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS004G005082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P07AtanP5_exact : (q11EdgeS004G005082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G005082P07AtanP5 := by
  have hBridge1 : q11EdgeS004G005082P07AtanP5 = N3.frac (83545864367277850719159244843885295132858504155769174525887391632768461315169269237314948049) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_0fc7ad567cfbce14
  have hBridge2 : q11EdgeS004G005082P07AtanP4 = N3.frac (34477833280786562428799152665836255781108880418705333046627156109472183361) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_094f44bc9c035ca3
  have hBridge3 : q11EdgeS004G005082P07AtanDown = N3.frac (1556655447) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1556655447 : Int) * (1556655447 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2423176180674769809 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G005082P07AtanDown * q11EdgeS004G005082P07AtanDown) = N3.frac (2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P07AtanDown ^ 2) = (q11EdgeS004G005082P07AtanDown * q11EdgeS004G005082P07AtanDown) := pow_two q11EdgeS004G005082P07AtanDown
  have hBridge10 : (q11EdgeS004G005082P07AtanDown ^ 2) = N3.frac (2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34477833280786562428799152665836255781108880418705333046627156109472183361 : Int) * (2423176180674769809 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (83545864367277850719159244843885295132858504155769174525887391632768461315169269237314948049 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P07AtanP4 * (q11EdgeS004G005082P07AtanDown ^ 2)) = N3.frac (83545864367277850719159244843885295132858504155769174525887391632768461315169269237314948049) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (83545864367277850719159244843885295132858504155769174525887391632768461315169269237314948049 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (83545864367277850719159244843885295132858504155769174525887391632768461315169269237314948049 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P07AtanP4 * (q11EdgeS004G005082P07AtanDown ^ 2)) = q11EdgeS004G005082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P07AtanDown ^ 2) 4 q11EdgeS004G005082P07AtanP4 q11EdgeS004G005082P07AtanP5 q11EdgeS004G005082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a4a44d724554f0d8 : q11EdgeS004G005082P07AtanP6 = N3.frac (202446348528672686246110532912188262102105377995398435762607192909776543721721018666729005876206855987868652641) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS004G005082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P07AtanP6_exact : (q11EdgeS004G005082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G005082P07AtanP6 := by
  have hBridge1 : q11EdgeS004G005082P07AtanP6 = N3.frac (202446348528672686246110532912188262102105377995398435762607192909776543721721018666729005876206855987868652641) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_a4a44d724554f0d8
  have hBridge2 : q11EdgeS004G005082P07AtanP5 = N3.frac (83545864367277850719159244843885295132858504155769174525887391632768461315169269237314948049) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_0fc7ad567cfbce14
  have hBridge3 : q11EdgeS004G005082P07AtanDown = N3.frac (1556655447) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1556655447 : Int) * (1556655447 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2423176180674769809 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G005082P07AtanDown * q11EdgeS004G005082P07AtanDown) = N3.frac (2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P07AtanDown ^ 2) = (q11EdgeS004G005082P07AtanDown * q11EdgeS004G005082P07AtanDown) := pow_two q11EdgeS004G005082P07AtanDown
  have hBridge10 : (q11EdgeS004G005082P07AtanDown ^ 2) = N3.frac (2423176180674769809) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (83545864367277850719159244843885295132858504155769174525887391632768461315169269237314948049 : Int) * (2423176180674769809 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (202446348528672686246110532912188262102105377995398435762607192909776543721721018666729005876206855987868652641 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P07AtanP5 * (q11EdgeS004G005082P07AtanDown ^ 2)) = N3.frac (202446348528672686246110532912188262102105377995398435762607192909776543721721018666729005876206855987868652641) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (202446348528672686246110532912188262102105377995398435762607192909776543721721018666729005876206855987868652641 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (202446348528672686246110532912188262102105377995398435762607192909776543721721018666729005876206855987868652641 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P07AtanP5 * (q11EdgeS004G005082P07AtanDown ^ 2)) = q11EdgeS004G005082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P07AtanDown ^ 2) 5 q11EdgeS004G005082P07AtanP5 q11EdgeS004G005082P07AtanP6 q11EdgeS004G005082P07AtanP5_exact hBridge19
def q11EdgeS004G005082P07AtanSeries : QI := ⟨((21081324292327686491723288427007421396408049543365416023226667989191468938940021555497040091143810033786555560178249487504171792035911914377 : Rat) / (5005 * 2 ^ 455)), ((21081324292751185630226265884502431417696220571130670985164530364402791636304022920169916571416279709465990956234166077216316878005911334007 : Rat) / (5005 * 2 ^ 455))⟩
def q11EdgeS004G005082P07AtanShifted : QI := ⟨((22599707207779853814181019235182321895129943555164520124798361674792259460428060010504904043881277865611343130733542934999682989161178075083489010109875001 : Rat) / (477313995361328125 * 2 ^ 455)), ((4519941441564048367873294518915808320135640082646418470966946565467676710115067859299237515658912374751890636011233086518388135685702369622207361790410587 : Rat) / (95462799072265625 * 2 ^ 455))⟩
def q11EdgeS004G005082P07AtanPositive : QI := ⟨((9430953503432579002359482893110693534860114438384072919274646982107588669284654625366201945902445787480763092343387733308406391821826468194661077917991077 : Rat) / (95462799072265625 * 2 ^ 455)), ((47154767517203283037204903214055382233803868457854114969380795944080162827910204417637912138254587445444966661480380661548328736550255312032917438990679239 : Rat) / (477313995361328125 * 2 ^ 455))⟩
def q11EdgeS004G005082P07AtanValue : QI := ⟨((1167543953221 : Rat) / 1099511627776), ((1167543953223 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d8a9923eac195618 : q11EdgeS004G005082P07AtanSeries.lo = N3.frac (21081324292327686491723288427007421396408049543365416023226667989191468938940021555497040091143810033786555560178249487504171792035911914377) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G005082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7d55cac15d738d53 : q11EdgeS004G005082P07AtanSeries.hi = N3.frac (21081324292751185630226265884502431417696220571130670985164530364402791636304022920169916571416279709465990956234166077216316878005911334007) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G005082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P07AtanSeries_exact : atser q11EdgeS004G005082P07AtanRatio = q11EdgeS004G005082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G005082P07AtanRatio q11EdgeS004G005082P07AtanDown q11EdgeS004G005082P07AtanUp q11EdgeS004G005082P07AtanH0 q11EdgeS004G005082P07AtanP6 q11EdgeS004G005082P07AtanSeries
    q11EdgeS004G005082P07AtanDown_exact q11EdgeS004G005082P07AtanUp_exact q11EdgeS004G005082P07AtanH0_exact q11EdgeS004G005082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P07AtanDown = N3.frac (1556655447) (34359738368) := rfl
  have hBridge5 : q11EdgeS004G005082P07AtanUp = N3.frac (49812974305) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G005082P07AtanH0 = N3.frac (882393589991401501546084179806169847876950878804638538669420383769361088675237954132211935910014113660363373) (((385 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_2632eaf8ea91fe2e
  have hBridge7 : q11EdgeS004G005082P07AtanP6 = N3.frac (202446348528672686246110532912188262102105377995398435762607192909776543721721018666729005876206855987868652641) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_a4a44d724554f0d8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt10 : (0 : Int) * 34359738368 ≤ (1556655447 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1556655447 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G005082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (1556655447 : Int) * (882393589991401501546084179806169847876950878804638538669420383769361088675237954132211935910014113660363373 : Int) * (((385 * 2 ^ 385 : Nat) : Int) : Int) = (1373582788257999830545690860015801697904816971242677430085873372727406330396159175321043868192738371876281752579742731 : Int) * 34359738368 * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G005082P07AtanDown * q11EdgeS004G005082P07AtanH0) = N3.frac (1373582788257999830545690860015801697904816971242677430085873372727406330396159175321043868192738371876281752579742731) (((385 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1556655447 : Int) * (202446348528672686246110532912188262102105377995398435762607192909776543721721018666729005876206855987868652641 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (315139211162418772725129943621830630890706006824530915965142085764383436337250675921952384670092410072260304054163585527 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G005082P07AtanDown * q11EdgeS004G005082P07AtanP6) = N3.frac (315139211162418772725129943621830630890706006824530915965142085764383436337250675921952384670092410072260304054163585527) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (315139211162418772725129943621830630890706006824530915965142085764383436337250675921952384670092410072260304054163585527 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (315139211162418772725129943621830630890706006824530915965142085764383436337250675921952384670092410072260304054163585527 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G005082P07AtanDown * q11EdgeS004G005082P07AtanP6) / (13 : Rat)) = N3.frac (315139211162418772725129943621830630890706006824530915965142085764383436337250675921952384670092410072260304054163585527) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((1373582788257999830545690860015801697904816971242677430085873372727406330396159175321043868192738371876281752579742731 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (315139211162418772725129943621830630890706006824530915965142085764383436337250675921952384670092410072260304054163585527 : Int) * ((385 * 2 ^ 385 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (21081324292327686491723288427007421396408049543365416023226667989191468938940021555497040091143810033786555560178249487504171792035911914377 : Int) * ((385 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G005082P07AtanDown * q11EdgeS004G005082P07AtanH0) - ((q11EdgeS004G005082P07AtanDown * q11EdgeS004G005082P07AtanP6) / (13 : Rat))) = N3.frac (21081324292327686491723288427007421396408049543365416023226667989191468938940021555497040091143810033786555560178249487504171792035911914377) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((1373582788257999830545690860015801697904816971242677430085873372727406330396159175321043868192738371876281752579742731 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (315139211162418772725129943621830630890706006824530915965142085764383436337250675921952384670092410072260304054163585527 : Int) * ((385 * 2 ^ 385 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (21081324292327686734380481022069876394758106132175001809070293244080274232099427594072286070826830493689891756149405243144605913741872770167 : Int) * ((385 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G005082P07AtanDown * q11EdgeS004G005082P07AtanH0) + ((q11EdgeS004G005082P07AtanDown * q11EdgeS004G005082P07AtanP6) / (13 : Rat))) = N3.frac (21081324292327686734380481022069876394758106132175001809070293244080274232099427594072286070826830493689891756149405243144605913741872770167) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((49812974305 : Int) * 34359738368 - (1556655447 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge43 : (q11EdgeS004G005082P07AtanUp - q11EdgeS004G005082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((21081324292327686734380481022069876394758106132175001809070293244080274232099427594072286070826830493689891756149405243144605913741872770167 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 455 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (21081324292751185630226265884502431417696220571130670985164530364402791636304022920169916571416279709465990956234166077216316878005911334007 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G005082P07AtanDown * q11EdgeS004G005082P07AtanH0) + ((q11EdgeS004G005082P07AtanDown * q11EdgeS004G005082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G005082P07AtanUp - q11EdgeS004G005082P07AtanDown)) = N3.frac (21081324292751185630226265884502431417696220571130670985164530364402791636304022920169916571416279709465990956234166077216316878005911334007) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G005082P07AtanSeries.lo = N3.frac (21081324292327686491723288427007421396408049543365416023226667989191468938940021555497040091143810033786555560178249487504171792035911914377) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_d8a9923eac195618
  have hBridge52 : q11EdgeS004G005082P07AtanSeries.hi = N3.frac (21081324292751185630226265884502431417696220571130670985164530364402791636304022920169916571416279709465990956234166077216316878005911334007) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_7d55cac15d738d53
  have hInt53 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (21081324292327686491723288427007421396408049543365416023226667989191468938940021555497040091143810033786555560178249487504171792035911914377 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (21081324292327686491723288427007421396408049543365416023226667989191468938940021555497040091143810033786555560178249487504171792035911914377 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G005082P07AtanDown * q11EdgeS004G005082P07AtanH0) - ((q11EdgeS004G005082P07AtanDown * q11EdgeS004G005082P07AtanP6) / (13 : Rat))) = q11EdgeS004G005082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (21081324292751185630226265884502431417696220571130670985164530364402791636304022920169916571416279709465990956234166077216316878005911334007 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (21081324292751185630226265884502431417696220571130670985164530364402791636304022920169916571416279709465990956234166077216316878005911334007 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G005082P07AtanDown * q11EdgeS004G005082P07AtanH0) + ((q11EdgeS004G005082P07AtanDown * q11EdgeS004G005082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G005082P07AtanUp - q11EdgeS004G005082P07AtanDown)) = q11EdgeS004G005082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ad8218489e6d6263 : q11EdgeS004G005082P07AtanShifted.lo = N3.frac (22599707207779853814181019235182321895129943555164520124798361674792259460428060010504904043881277865611343130733542934999682989161178075083489010109875001) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G005082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5f0e3a5bb8cd5956 : q11EdgeS004G005082P07AtanShifted.hi = N3.frac (4519941441564048367873294518915808320135640082646418470966946565467676710115067859299237515658912374751890636011233086518388135685702369622207361790410587) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G005082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P07AtanShifted_exact : atanS q11EdgeS004G005082P07AtanReduced = q11EdgeS004G005082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G005082P07AtanReduced q11EdgeS004G005082P07AtanRatio q11EdgeS004G005082P07AtanIndex q11EdgeS004G005082P07AtanSeries q11EdgeS004G005082P07AtanShifted
    q11EdgeS004G005082P07AtanIndex_exact q11EdgeS004G005082P07AtanRatio_exact q11EdgeS004G005082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G005082P07AtanSeries.lo = N3.frac (21081324292327686491723288427007421396408049543365416023226667989191468938940021555497040091143810033786555560178249487504171792035911914377) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_d8a9923eac195618
  have hBridge9 : q11EdgeS004G005082P07AtanSeries.hi = N3.frac (21081324292751185630226265884502431417696220571130670985164530364402791636304022920169916571416279709465990956234166077216316878005911334007) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_7d55cac15d738d53
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) + (21081324292327686491723288427007421396408049543365416023226667989191468938940021555497040091143810033786555560178249487504171792035911914377 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) = (22599707207779853814181019235182321895129943555164520124798361674792259460428060010504904043881277865611343130733542934999682989161178075083489010109875001 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G005082P07AtanSeries.lo) = N3.frac (22599707207779853814181019235182321895129943555164520124798361674792259460428060010504904043881277865611343130733542934999682989161178075083489010109875001) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) + (21081324292751185630226265884502431417696220571130670985164530364402791636304022920169916571416279709465990956234166077216316878005911334007 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) = (4519941441564048367873294518915808320135640082646418470966946565467676710115067859299237515658912374751890636011233086518388135685702369622207361790410587 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G005082P07AtanSeries.hi) = N3.frac (4519941441564048367873294518915808320135640082646418470966946565467676710115067859299237515658912374751890636011233086518388135685702369622207361790410587) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G005082P07AtanShifted.lo = N3.frac (22599707207779853814181019235182321895129943555164520124798361674792259460428060010504904043881277865611343130733542934999682989161178075083489010109875001) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_ad8218489e6d6263
  have hBridge21 : q11EdgeS004G005082P07AtanShifted.hi = N3.frac (4519941441564048367873294518915808320135640082646418470966946565467676710115067859299237515658912374751890636011233086518388135685702369622207361790410587) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_5f0e3a5bb8cd5956
  have hInt22 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (22599707207779853814181019235182321895129943555164520124798361674792259460428060010504904043881277865611343130733542934999682989161178075083489010109875001 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (22599707207779853814181019235182321895129943555164520124798361674792259460428060010504904043881277865611343130733542934999682989161178075083489010109875001 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G005082P07AtanSeries.lo) = q11EdgeS004G005082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (4519941441564048367873294518915808320135640082646418470966946565467676710115067859299237515658912374751890636011233086518388135685702369622207361790410587 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) = (4519941441564048367873294518915808320135640082646418470966946565467676710115067859299237515658912374751890636011233086518388135685702369622207361790410587 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G005082P07AtanSeries.hi) = q11EdgeS004G005082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G005082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3a7e721c213c89af : q11EdgeS004G005082P07AtanPositive.lo = N3.frac (9430953503432579002359482893110693534860114438384072919274646982107588669284654625366201945902445787480763092343387733308406391821826468194661077917991077) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G005082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4599732b02f59265 : q11EdgeS004G005082P07AtanPositive.hi = N3.frac (47154767517203283037204903214055382233803868457854114969380795944080162827910204417637912138254587445444966661480380661548328736550255312032917438990679239) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G005082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P07AtanPositive_exact : atanP q11EdgeS004G005082P07AtanMagnitude = q11EdgeS004G005082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G005082P07AtanMagnitude q11EdgeS004G005082P07AtanReduced q11EdgeS004G005082P07AtanShifted q11EdgeS004G005082P07AtanPositive
    q11EdgeS004G005082P07AtanReduced_exact q11EdgeS004G005082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P07AtanMagnitude = N3.frac (29415082181468760323) (16411949386250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (16411949386250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16411949386249999999 rfl
  have hInt7 : (1 : Int) * 16411949386250000000 < (29415082181468760323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13003132795218760322 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G005082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G005082P07AtanShifted.lo = N3.frac (22599707207779853814181019235182321895129943555164520124798361674792259460428060010504904043881277865611343130733542934999682989161178075083489010109875001) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_ad8218489e6d6263
  have hBridge24 : q11EdgeS004G005082P07AtanShifted.hi = N3.frac (4519941441564048367873294518915808320135640082646418470966946565467676710115067859299237515658912374751890636011233086518388135685702369622207361790410587) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_5f0e3a5bb8cd5956
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) - (4519941441564048367873294518915808320135640082646418470966946565467676710115067859299237515658912374751890636011233086518388135685702369622207361790410587 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) = (9430953503432579002359482893110693534860114438384072919274646982107588669284654625366201945902445787480763092343387733308406391821826468194661077917991077 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G005082P07AtanShifted.hi) = N3.frac (9430953503432579002359482893110693534860114438384072919274646982107588669284654625366201945902445787480763092343387733308406391821826468194661077917991077) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) - (22599707207779853814181019235182321895129943555164520124798361674792259460428060010504904043881277865611343130733542934999682989161178075083489010109875001 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) = (47154767517203283037204903214055382233803868457854114969380795944080162827910204417637912138254587445444966661480380661548328736550255312032917438990679239 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G005082P07AtanShifted.lo) = N3.frac (47154767517203283037204903214055382233803868457854114969380795944080162827910204417637912138254587445444966661480380661548328736550255312032917438990679239) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G005082P07AtanPositive.lo = N3.frac (9430953503432579002359482893110693534860114438384072919274646982107588669284654625366201945902445787480763092343387733308406391821826468194661077917991077) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_3a7e721c213c89af
  have hBridge46 : q11EdgeS004G005082P07AtanPositive.hi = N3.frac (47154767517203283037204903214055382233803868457854114969380795944080162827910204417637912138254587445444966661480380661548328736550255312032917438990679239) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_4599732b02f59265
  have hInt47 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (9430953503432579002359482893110693534860114438384072919274646982107588669284654625366201945902445787480763092343387733308406391821826468194661077917991077 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) = (9430953503432579002359482893110693534860114438384072919274646982107588669284654625366201945902445787480763092343387733308406391821826468194661077917991077 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G005082P07AtanShifted.hi) = q11EdgeS004G005082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (47154767517203283037204903214055382233803868457854114969380795944080162827910204417637912138254587445444966661480380661548328736550255312032917438990679239 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (47154767517203283037204903214055382233803868457854114969380795944080162827910204417637912138254587445444966661480380661548328736550255312032917438990679239 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G005082P07AtanShifted.lo) = q11EdgeS004G005082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G005082P07AtanValue_exact : atanI q11EdgeS004G005082P07AtanArgument = q11EdgeS004G005082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G005082P07AtanArgument q11EdgeS004G005082P07AtanMagnitude q11EdgeS004G005082P07AtanPositive q11EdgeS004G005082P07AtanValue
    q11EdgeS004G005082P07AtanMagnitude_exact q11EdgeS004G005082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P07AtanArgument = N3.frac (29415082181468760323) (16411949386250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (16411949386250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16411949386249999999 rfl
  have hInt7 : (0 : Int) * 16411949386250000000 ≤ (29415082181468760323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29415082181468760323 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G005082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G005082P07AtanPositive.lo = N3.frac (9430953503432579002359482893110693534860114438384072919274646982107588669284654625366201945902445787480763092343387733308406391821826468194661077917991077) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_3a7e721c213c89af
  have hBridge10 : q11EdgeS004G005082P07AtanPositive.hi = N3.frac (47154767517203283037204903214055382233803868457854114969380795944080162827910204417637912138254587445444966661480380661548328736550255312032917438990679239) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_4599732b02f59265
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1167543953221 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) ≤ (9430953503432579002359482893110693534860114438384072919274646982107588669284654625366201945902445787480763092343387733308406391821826468194661077917991077 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5238797787094890316939137258021091868761891747693395190249175334238914100567903485769548385304644691340459181695741208804844519696561014241138108113354752 rfl
  have hInt13 : (9430953503432579002359482893110693534860114438384072919274646982107588669284654625366201945902445787480763092343387733308406391821826468194661077917991077 : Int) * 1099511627776 < ((1167543953221 : Int)+1) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3642617777112903841262439056626033850085703492150420463336904858385840872595076509952097632328135205221104345255826712477725502645275785758861891886645247 rfl
  have hBridge14 : (rdn q11EdgeS004G005082P07AtanPositive.lo) = N3.frac (1167543953221) 1099511627776 := root129_rdn_cert (1167543953221 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1167543953223 : Int)-1) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) < (47154767517203283037204903214055382233803868457854114969380795944080162827910204417637912138254587445444966661480380661548328736550255312032917438990679239 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 26194014672881880359432963488813118143971931741238502428990153017625316063190709382925408016048264818731932339651099571643686397913005038858900564778942463 rfl
  have hInt17 : (47154767517203283037204903214055382233803868457854114969380795944080162827910204417637912138254587445444966661480380661548328736550255312032917438990679239 : Int) * 1099511627776 ≤ (1167543953223 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18213063148157090431574918084422510450266044457980575838940247945498458802624190595682822072115634664075885295106740034769163713796178961141099435221057536 rfl
  have hBridge18 : (rup q11EdgeS004G005082P07AtanPositive.hi) = N3.frac (1167543953223) 1099511627776 := root129_rup_cert (1167543953223 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G005082P07AtanValue.lo = N3.frac (1167543953221) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G005082P07AtanValue.hi = N3.frac (1167543953223) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1167543953221 : Int) * 1099511627776 = (1167543953221 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G005082P07AtanPositive.lo) = q11EdgeS004G005082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1167543953223 : Int) * 1099511627776 = (1167543953223 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G005082P07AtanPositive.hi) = q11EdgeS004G005082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G005082P07 : EV := ⟨⟨((-225186797103 : Rat) / 1099511627776), ((-225186797095 : Rat) / 1099511627776)⟩, ⟨((481945482863 : Rat) / 2199023255552), ((481945482875 : Rat) / 2199023255552)⟩, ⟨((1167543953221 : Rat) / 1099511627776), ((1167543953223 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G005082P07AtU_exact : edge q11EdgeS004G005082P07U q11EdgeS004G005082Y = q11EdgeS004G005082P07 := by
  refine q11Edge082_exact q11EdgeS004G005082P07U q11EdgeS004G005082Y q11EdgeS004G005082P07LogArgument q11EdgeS004G005082P07AtanArgument q11EdgeS004G005082P07LogValue q11EdgeS004G005082P07AtanValue q11EdgeS004G005082P07
    q11EdgeS004G005082P07LogArgument_exact q11EdgeS004G005082P07AtanArgument_exact q11EdgeS004G005082P07LogValue_exact q11EdgeS004G005082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P07U = N3.frac (29415082181468760323) (27054515227831900625) := rfl
  have hBridge5 : q11EdgeS004G005082Y = N3.frac (26259119018000000) (43287224364531041) := rfl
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
  have hInt17 : 0 < (27054515227831900625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27054515227831900624 rfl
  have hInt18 : (0 : Int) * 27054515227831900625 ≤ (29415082181468760323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29415082181468760323 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G005082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (43287224364531041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43287224364531040 rfl
  have hInt22 : (0 : Int) * 43287224364531041 ≤ (26259119018000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26259119018000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G005082P07LogValue.lo = N3.frac (481945482863) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G005082P07LogValue.hi = N3.frac (481945482875) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (481945482863 : Int) * (2199023255552 : Int) = (481945482863 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P07LogValue.lo) = N3.frac (481945482863) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (481945482875 : Int) * (2199023255552 : Int) = (481945482875 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P07LogValue.hi) = N3.frac (481945482875) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G005082P07AtanValue.lo = N3.frac (1167543953221) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G005082P07AtanValue.hi = N3.frac (1167543953223) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((481945482863 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1717077772689 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1717077772689) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (27054515227831900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (59493508153688065110987243520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29415082181468760323 : Int) * (-1717077772689 : Int) * (59493508153688065110987243520000 : Int) = (-50507983795620270286050816218547 : Int) * 27054515227831900625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P07LogValue.lo) - (1 : Rat))) = N3.frac (-50507983795620270286050816218547) (59493508153688065110987243520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (371834425960550406943670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (26259119018000000 : Int) * (1167543953221 : Int) * (371834425960550406943670272 : Int) = (239520903331066120757640625 : Int) * 43287224364531041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G005082Y * q11EdgeS004G005082P07AtanValue.lo) = N3.frac (239520903331066120757640625) (371834425960550406943670272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (59493508153688065110987243520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (371834425960550406943670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (59493508153688065110987243520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-50507983795620270286050816218547 : Int) * 371834425960550406943670272 + (239520903331066120757640625 : Int) * 59493508153688065110987243520000) * (59493508153688065110987243520000 : Int) = (-12184639262649690964828316218547 : Int) * 59493508153688065110987243520000 * 371834425960550406943670272 := rfl
  have hBridge57 : ((q11EdgeS004G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P07AtanValue.lo)) = N3.frac (-12184639262649690964828316218547) (59493508153688065110987243520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((481945482875 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1717077772677 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1717077772677) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (27054515227831900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (59493508153688065110987243520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29415082181468760323 : Int) * (-1717077772677 : Int) * (59493508153688065110987243520000 : Int) = (-50507983795267289299873191094671 : Int) * 27054515227831900625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P07LogValue.hi) - (1 : Rat))) = N3.frac (-50507983795267289299873191094671) (59493508153688065110987243520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (371834425960550406943670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (26259119018000000 : Int) * (1167543953223 : Int) * (371834425960550406943670272 : Int) = (239520903331476419492296875 : Int) * 43287224364531041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G005082Y * q11EdgeS004G005082P07AtanValue.hi) = N3.frac (239520903331476419492296875) (371834425960550406943670272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (59493508153688065110987243520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (371834425960550406943670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (59493508153688065110987243520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-50507983795267289299873191094671 : Int) * 371834425960550406943670272 + (239520903331476419492296875 : Int) * 59493508153688065110987243520000) * (59493508153688065110987243520000 : Int) = (-12184639262231062181105691094671 : Int) * 59493508153688065110987243520000 * 371834425960550406943670272 := rfl
  have hBridge77 : ((q11EdgeS004G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P07AtanValue.hi)) = N3.frac (-12184639262231062181105691094671) (59493508153688065110987243520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (59493508153688065110987243520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-225186797103 : Int) * 59493508153688065110987243520000 ≤ (-12184639262649690964828316218547 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10908347698795652727618590998528 rfl
  have hInt80 : (-12184639262649690964828316218547 : Int) * 1099511627776 < ((-225186797103 : Int)+1) * 59493508153688065110987243520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48585160454892412383368652521471 rfl
  have hBridge81 : (rdn ((q11EdgeS004G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P07AtanValue.lo))) = N3.frac (-225186797103) 1099511627776 := root129_rdn_cert (-225186797103 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (59493508153688065110987243520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-225186797095 : Int)-1) * 59493508153688065110987243520000 < (-12184639262231062181105691094671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54741006047729799783442288738303 rfl
  have hInt84 : (-12184639262231062181105691094671 : Int) * 1099511627776 ≤ (-225186797095 : Int) * 59493508153688065110987243520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4752502105958265327544954781696 rfl
  have hBridge85 : (rup ((q11EdgeS004G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P07AtanValue.hi))) = N3.frac (-225186797095) 1099511627776 := root129_rup_cert (-225186797095 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G005082P07.g.lo = N3.frac (-225186797103) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-225186797103 : Int) * 1099511627776 = (-225186797103 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P07AtanValue.lo))) = q11EdgeS004G005082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G005082P07.g.hi = N3.frac (-225186797095) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-225186797095 : Int) * 1099511627776 = (-225186797095 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P07AtanValue.hi))) = q11EdgeS004G005082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G005082P07.l.lo = N3.frac (481945482863) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (481945482863 : Int) * 2199023255552 = (481945482863 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P07LogValue.lo) = q11EdgeS004G005082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G005082P07.l.hi = N3.frac (481945482875) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (481945482875 : Int) * 2199023255552 = (481945482875 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P07LogValue.hi) = q11EdgeS004G005082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G005082P07.a.lo = N3.frac (1167543953221) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1167543953221 : Int) * 1099511627776 = (1167543953221 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G005082P07AtanValue.lo = q11EdgeS004G005082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G005082P07.a.hi = N3.frac (1167543953223) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1167543953223 : Int) * 1099511627776 = (1167543953223 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G005082P07AtanValue.hi = q11EdgeS004G005082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G005082P07_exact : edge (q11EdgeS004G005082X - pinnedEdge 7) q11EdgeS004G005082Y = q11EdgeS004G005082P07 := by
  rw [q11EdgeS004G005082P07U_exact]
  exact q11EdgeS004G005082P07AtU_exact

end Li2Lean.P0.Q11Data
end
