/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G009.Coordinates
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
def q11EdgeS001G009082P02U : Rat := ((9527309439972259418021 : Rat) / 5007214026496063645000)
def q11EdgeS001G009082P02LogArgument : Rat := ((90958780546724564186604028376368533619556441 : Rat) / 25072192307138922358311448679890686025000000)
def q11EdgeS001G009082P02AtanArgument : Rat := ((9527309439972259418021 : Rat) / 434919971650000000000)
theorem q11EdgeS001G009082P02U_exact : q11EdgeS001G009082X - pinnedEdge 2 = q11EdgeS001G009082P02U := by
  have hBridge1 : q11EdgeS001G009082X = N3.frac (12030916453220291240521) (5007214026496063645000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030916453220291240521 : Int) * 32 - (16 : Int) * 5007214026496063645000) * (5007214026496063645000 : Int) = (9527309439972259418021 : Int) * 5007214026496063645000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G009082X - pinnedEdge 2) = N3.frac (9527309439972259418021) (5007214026496063645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G009082P02U = N3.frac (9527309439972259418021) (5007214026496063645000) := rfl
  have hInt9 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9527309439972259418021 : Int) * 5007214026496063645000 = (9527309439972259418021 : Int) * 5007214026496063645000 := rfl
  have hBridge12 : (q11EdgeS001G009082X - pinnedEdge 2) = q11EdgeS001G009082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G009082P02LogArgument_exact : q11EdgeS001G009082P02U ^ 2 + q11EdgeS001G009082Y ^ 2 = q11EdgeS001G009082P02LogArgument := by
  have hBridge1 : q11EdgeS001G009082P02U = N3.frac (9527309439972259418021) (5007214026496063645000) := rfl
  have hInt2 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9527309439972259418021 : Int) * (9527309439972259418021 : Int) * (25072192307138922358311448679890686025000000 : Int) = (90769625164984527382881528376368533619556441 : Int) * 5007214026496063645000 * 5007214026496063645000 := rfl
  have hBridge6 : (q11EdgeS001G009082P02U * q11EdgeS001G009082P02U) = N3.frac (90769625164984527382881528376368533619556441) (25072192307138922358311448679890686025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P02U ^ 2) = (q11EdgeS001G009082P02U * q11EdgeS001G009082P02U) := pow_two q11EdgeS001G009082P02U
  have hBridge8 : (q11EdgeS001G009082P02U ^ 2) = N3.frac (90769625164984527382881528376368533619556441) (25072192307138922358311448679890686025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082Y = N3.frac (86983994330000000) (1001442805299212729) := rfl
  have hInt10 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002887692285556894332457947195627441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (86983994330000000 : Int) * (86983994330000000 : Int) * (1002887692285556894332457947195627441 : Int) = (7566215269601472148900000000000000 : Int) * 1001442805299212729 * 1001442805299212729 := rfl
  have hBridge14 : (q11EdgeS001G009082Y * q11EdgeS001G009082Y) = N3.frac (7566215269601472148900000000000000) (1002887692285556894332457947195627441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G009082Y ^ 2) = (q11EdgeS001G009082Y * q11EdgeS001G009082Y) := pow_two q11EdgeS001G009082Y
  have hBridge16 : (q11EdgeS001G009082Y ^ 2) = N3.frac (7566215269601472148900000000000000) (1002887692285556894332457947195627441) := hBridge15.trans hBridge14
  have hInt17 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1002887692285556894332457947195627441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((90769625164984527382881528376368533619556441 : Int) * 1002887692285556894332457947195627441 + (7566215269601472148900000000000000 : Int) * 25072192307138922358311448679890686025000000) * (25072192307138922358311448679890686025000000 : Int) = (90958780546724564186604028376368533619556441 : Int) * 25072192307138922358311448679890686025000000 * 1002887692285556894332457947195627441 := rfl
  have hBridge21 : ((q11EdgeS001G009082P02U ^ 2) + (q11EdgeS001G009082Y ^ 2)) = N3.frac (90958780546724564186604028376368533619556441) (25072192307138922358311448679890686025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G009082P02LogArgument = N3.frac (90958780546724564186604028376368533619556441) (25072192307138922358311448679890686025000000) := rfl
  have hInt23 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90958780546724564186604028376368533619556441 : Int) * 25072192307138922358311448679890686025000000 = (90958780546724564186604028376368533619556441 : Int) * 25072192307138922358311448679890686025000000 := rfl
  have hBridge26 : ((q11EdgeS001G009082P02U ^ 2) + (q11EdgeS001G009082Y ^ 2)) = q11EdgeS001G009082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G009082P02AtanArgument_exact : q11EdgeS001G009082P02U / q11EdgeS001G009082Y = q11EdgeS001G009082P02AtanArgument := by
  have hBridge1 : q11EdgeS001G009082P02U = N3.frac (9527309439972259418021) (5007214026496063645000) := rfl
  have hBridge2 : q11EdgeS001G009082Y = N3.frac (86983994330000000) (1001442805299212729) := rfl
  have hInt3 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (86983994330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9527309439972259418021 : Int) * 1001442805299212729 * (434919971650000000000 : Int) = (9527309439972259418021 : Int) * 5007214026496063645000 * (86983994330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G009082P02U / q11EdgeS001G009082Y) = N3.frac (9527309439972259418021) (434919971650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G009082P02AtanArgument = N3.frac (9527309439972259418021) (434919971650000000000) := rfl
  have hInt10 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9527309439972259418021 : Int) * 434919971650000000000 = (9527309439972259418021 : Int) * 434919971650000000000 := rfl
  have hBridge13 : (q11EdgeS001G009082P02U / q11EdgeS001G009082Y) = q11EdgeS001G009082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G009082P02LogK : Int := 2
def q11EdgeS001G009082P02LogDown : Rat := ((997222696307 : Rat) / 1099511627776)
def q11EdgeS001G009082P02LogUp : Rat := ((249305674077 : Rat) / 274877906944)
def q11EdgeS001G009082P02LogY : Rat := ((-102288931469 : Rat) / 2096734324083)
theorem q11EdgeS001G009082P02LogK_exact : logRed q11EdgeS001G009082P02LogArgument = q11EdgeS001G009082P02LogK := by
  have hBridge1 : q11EdgeS001G009082P02LogArgument = N3.frac (90958780546724564186604028376368533619556441) (25072192307138922358311448679890686025000000) := rfl
  have hInt2 : (25072192307138922358311448679890686025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5549079464894899370719971442239220463506839 : Int) * 90958780546724564186604028376368533619556441 + (20131366858573219466528884359645758355707302 : Int) * 25072192307138922358311448679890686025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G009082P02LogArgument.num = (90958780546724564186604028376368533619556441 : Int) ∧ q11EdgeS001G009082P02LogArgument.den = (25072192307138922358311448679890686025000000 : Nat) := N3.canonical hInt2 (-5549079464894899370719971442239220463506839) (20131366858573219466528884359645758355707302) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 90958780546724564186604028376368533619556441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (90958780546724564186604028376368533619556441 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 90958780546724564186604028376368533619556441 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25072192307138922358311448679890686025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25072192307138922358311448679890686025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25072192307138922358311448679890686025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100288769228555689433245794719562744100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (90958780546724564186604028376368533619556441 : Int) * 1 * (100288769228555689433245794719562744100000000 : Int) = (90958780546724564186604028376368533619556441 : Int) * 25072192307138922358311448679890686025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G009082P02LogArgument / pow2z (2 : Int)) = N3.frac (90958780546724564186604028376368533619556441) (100288769228555689433245794719562744100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100288769228555689433245794719562744100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100288769228555689433245794719562744099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (90958780546724564186604028376368533619556441 : Int) * 3 ≤ (4 : Int) * 100288769228555689433245794719562744100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128278735274049065173171093749145375541330677 rfl
  have hBridge42 : (q11EdgeS001G009082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100288769228555689433245794719562744100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100288769228555689433245794719562744099999999 rfl
  have hInt45 : (2 : Int) * 100288769228555689433245794719562744100000000 ≤ (90958780546724564186604028376368533619556441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72298803183062313693320495689980112658669323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G009082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G009082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G009082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 90958780546724564186604028376368533619556441 : Int) - (Nat.log2 25072192307138922358311448679890686025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G009082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G009082P02LogDown_exact : rdn (q11EdgeS001G009082P02LogArgument / pow2z q11EdgeS001G009082P02LogK) = q11EdgeS001G009082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G009082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G009082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G009082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P02LogArgument = N3.frac (90958780546724564186604028376368533619556441) (25072192307138922358311448679890686025000000) := rfl
  have hInt10 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100288769228555689433245794719562744100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90958780546724564186604028376368533619556441 : Int) * 1 * (100288769228555689433245794719562744100000000 : Int) = (90958780546724564186604028376368533619556441 : Int) * 25072192307138922358311448679890686025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P02LogArgument / pow2z q11EdgeS001G009082P02LogK) = N3.frac (90958780546724564186604028376368533619556441) (100288769228555689433245794719562744100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100288769228555689433245794719562744100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (997222696307 : Int) * 100288769228555689433245794719562744100000000 ≤ (90958780546724564186604028376368533619556441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38291838010508556748478180238827512315305216 rfl
  have hInt18 : (90958780546724564186604028376368533619556441 : Int) * 1099511627776 < ((997222696307 : Int)+1) * 100288769228555689433245794719562744100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61996931218047132684767614480735231784694783 rfl
  have hBridge19 : (rdn (q11EdgeS001G009082P02LogArgument / pow2z q11EdgeS001G009082P02LogK)) = N3.frac (997222696307) 1099511627776 := root129_rdn_cert (997222696307 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G009082P02LogDown = N3.frac (997222696307) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (997222696307 : Int) * 1099511627776 = (997222696307 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G009082P02LogArgument / pow2z q11EdgeS001G009082P02LogK)) = q11EdgeS001G009082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G009082P02LogUp_exact : rup (q11EdgeS001G009082P02LogArgument / pow2z q11EdgeS001G009082P02LogK) = q11EdgeS001G009082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G009082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G009082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G009082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P02LogArgument = N3.frac (90958780546724564186604028376368533619556441) (25072192307138922358311448679890686025000000) := rfl
  have hInt10 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100288769228555689433245794719562744100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90958780546724564186604028376368533619556441 : Int) * 1 * (100288769228555689433245794719562744100000000 : Int) = (90958780546724564186604028376368533619556441 : Int) * 25072192307138922358311448679890686025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P02LogArgument / pow2z q11EdgeS001G009082P02LogK) = N3.frac (90958780546724564186604028376368533619556441) (100288769228555689433245794719562744100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100288769228555689433245794719562744100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((997222696308 : Int)-1) * 100288769228555689433245794719562744100000000 < (90958780546724564186604028376368533619556441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38291838010508556748478180238827512315305215 rfl
  have hInt18 : (90958780546724564186604028376368533619556441 : Int) * 1099511627776 ≤ (997222696308 : Int) * 100288769228555689433245794719562744100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61996931218047132684767614480735231784694784 rfl
  have hBridge19 : (rup (q11EdgeS001G009082P02LogArgument / pow2z q11EdgeS001G009082P02LogK)) = N3.frac (997222696308) 1099511627776 := root129_rup_cert (997222696308 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G009082P02LogUp = N3.frac (249305674077) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (997222696308 : Int) * 274877906944 = (249305674077 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G009082P02LogArgument / pow2z q11EdgeS001G009082P02LogK)) = q11EdgeS001G009082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G009082P02LogY_exact : logCoordinate q11EdgeS001G009082P02LogDown = q11EdgeS001G009082P02LogY := by
  have hBridge1 : q11EdgeS001G009082P02LogDown = N3.frac (997222696307) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((997222696307 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-102288931469 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G009082P02LogDown - (1 : Rat)) = N3.frac (-102288931469) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((997222696307 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2096734324083 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G009082P02LogDown + (1 : Rat)) = N3.frac (2096734324083) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2096734324083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2096734324083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-102288931469 : Int) * 1099511627776 * (2096734324083 : Int) = (-102288931469 : Int) * 1099511627776 * (2096734324083 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G009082P02LogDown - (1 : Rat)) / (q11EdgeS001G009082P02LogDown + (1 : Rat))) = N3.frac (-102288931469) (2096734324083) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G009082P02LogDown = ((q11EdgeS001G009082P02LogDown - (1 : Rat)) / (q11EdgeS001G009082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G009082P02LogDown = N3.frac (-102288931469) (2096734324083) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G009082P02LogY = N3.frac (-102288931469) (2096734324083) := rfl
  have hInt23 : (2096734324083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2096734324083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-102288931469 : Int) * 2096734324083 = (-102288931469 : Int) * 2096734324083 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G009082P02LogDown = q11EdgeS001G009082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G009082P02LogH0 : Rat := ((30131473721742768596322279731335394791168475450090468511483901495396292743087825161343273913022744128388667310540948161109948 : Rat) / 30107554586324313531439027443640370649320076788299374843849531563376098707038007408160125920151283891763843305271642278846565)
def q11EdgeS001G009082P02LogH1 : Rat := ((2286062995450931840482904820869886121966380493875251843923371470564713439038640813394256275325749503 : Rat) / 6848392971672272833669670459384013285930982661866245694130111405192516304072861584459662010557589085)
def q11EdgeS001G009082P02LogH2 : Rat := ((312083558097706599905344016440503881919071953644310438308592155598522792928 : Rat) / 1557764718485429096278715136374502724562126442927898318804760866021310031765)
def q11EdgeS001G009082P02LogH3 : Rat := ((10142657122770630102934072986673410851444602243915 : Rat) / 70867163382577971490537308045856860003582231171177)
def q11EdgeS001G009082P02LogH4 : Rat := ((1794570752339828578451164 : Rat) / 16119747694555247870566593)
def q11EdgeS001G009082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G009082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G009082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G009082P02LogP1 : Rat := ((10463025501069778497961 : Rat) / 4396294825787794873790889)
def q11EdgeS001G009082P02LogP2 : Rat := ((109474902636036489408179708045699693281157521 : Rat) / 19327408195248537679237447648870052728249699410321)
def q11EdgeS001G009082P02LogP3 : Rat := ((1145438698007980904514670028974181030043217936363380596478818314681 : Rat) / 84968984644659768887929916529518330430661442341521726480259683601162365369)
def q11EdgeS001G009082P02LogP4 : Rat := ((11984754307169669097311438932064668826243999102197161946040877613559609867731657614865441 : Rat) / 373548707545760336381982025057309815596235417919977037861642440283228162040337904606890655121323041)
def q11EdgeS001G009082P02LogP5 : Rat := ((125396789939972113052887160807984627462213751165722217725893638954566021600267990432445414817184979298107865801 : Rat) / 1642230250163144374442128769653111126326549642998147718755428994365969020383891313172370504735524575914391453014816851573449)
def q11EdgeS001G009082P02LogP6 : Rat := ((1312029810894218477752355614612488669788730426799711467988562881537989931734414867638574574950173651316324422190261638225953140131761 : Rat) / 7219728351544427591750647364075169860916011169939844838673247570519398714239839655322515723820250952423410205903901142815597196688425590051050506161)
theorem q11EdgeS001G009082P02LogH6_exact : hsum (q11EdgeS001G009082P02LogY ^ 2) 6 0 = q11EdgeS001G009082P02LogH6 := by
  have hBridge1 : q11EdgeS001G009082P02LogY = N3.frac (-102288931469) (2096734324083) := rfl
  have hInt2 : (2096734324083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096734324083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4396294825787794873790889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102288931469 : Int) * (-102288931469 : Int) * (4396294825787794873790889 : Int) = (10463025501069778497961 : Int) * 2096734324083 * 2096734324083 := rfl
  have hBridge6 : (q11EdgeS001G009082P02LogY * q11EdgeS001G009082P02LogY) = N3.frac (10463025501069778497961) (4396294825787794873790889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P02LogY ^ 2) = (q11EdgeS001G009082P02LogY * q11EdgeS001G009082P02LogY) := pow_two q11EdgeS001G009082P02LogY
  have hBridge8 : (q11EdgeS001G009082P02LogY ^ 2) = N3.frac (10463025501069778497961) (4396294825787794873790889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G009082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G009082P02LogH5_exact : hsum (q11EdgeS001G009082P02LogY ^ 2) 5 1 = q11EdgeS001G009082P02LogH5 := by
  have hBridge1 : q11EdgeS001G009082P02LogY = N3.frac (-102288931469) (2096734324083) := rfl
  have hInt2 : (2096734324083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096734324083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4396294825787794873790889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102288931469 : Int) * (-102288931469 : Int) * (4396294825787794873790889 : Int) = (10463025501069778497961 : Int) * 2096734324083 * 2096734324083 := rfl
  have hBridge6 : (q11EdgeS001G009082P02LogY * q11EdgeS001G009082P02LogY) = N3.frac (10463025501069778497961) (4396294825787794873790889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P02LogY ^ 2) = (q11EdgeS001G009082P02LogY * q11EdgeS001G009082P02LogY) := pow_two q11EdgeS001G009082P02LogY
  have hBridge8 : (q11EdgeS001G009082P02LogY ^ 2) = N3.frac (10463025501069778497961) (4396294825787794873790889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4396294825787794873790889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10463025501069778497961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4396294825787794873790889 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G009082P02LogY ^ 2) * q11EdgeS001G009082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G009082P02LogY ^ 2) * q11EdgeS001G009082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G009082P02LogY ^ 2) * q11EdgeS001G009082P02LogH6)) = q11EdgeS001G009082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P02LogY ^ 2) 5 0 q11EdgeS001G009082P02LogH6 q11EdgeS001G009082P02LogH5 q11EdgeS001G009082P02LogH6_exact hBridge32
theorem q11EdgeS001G009082P02LogH4_exact : hsum (q11EdgeS001G009082P02LogY ^ 2) 4 2 = q11EdgeS001G009082P02LogH4 := by
  have hBridge1 : q11EdgeS001G009082P02LogY = N3.frac (-102288931469) (2096734324083) := rfl
  have hInt2 : (2096734324083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096734324083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4396294825787794873790889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102288931469 : Int) * (-102288931469 : Int) * (4396294825787794873790889 : Int) = (10463025501069778497961 : Int) * 2096734324083 * 2096734324083 := rfl
  have hBridge6 : (q11EdgeS001G009082P02LogY * q11EdgeS001G009082P02LogY) = N3.frac (10463025501069778497961) (4396294825787794873790889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P02LogY ^ 2) = (q11EdgeS001G009082P02LogY * q11EdgeS001G009082P02LogY) := pow_two q11EdgeS001G009082P02LogY
  have hBridge8 : (q11EdgeS001G009082P02LogY ^ 2) = N3.frac (10463025501069778497961) (4396294825787794873790889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P02LogH4 = N3.frac (1794570752339828578451164) (16119747694555247870566593) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4396294825787794873790889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48359243083665743611699779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10463025501069778497961 : Int) * (1 : Int) * (48359243083665743611699779 : Int) = (10463025501069778497961 : Int) * 4396294825787794873790889 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G009082P02LogY ^ 2) * q11EdgeS001G009082P02LogH5) = N3.frac (10463025501069778497961) (48359243083665743611699779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48359243083665743611699779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16119747694555247870566593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48359243083665743611699779 + (10463025501069778497961 : Int) * 9) * (16119747694555247870566593 : Int) = (1794570752339828578451164 : Int) * 9 * 48359243083665743611699779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G009082P02LogY ^ 2) * q11EdgeS001G009082P02LogH5)) = N3.frac (1794570752339828578451164) (16119747694555247870566593) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16119747694555247870566593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16119747694555247870566593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1794570752339828578451164 : Int) * 16119747694555247870566593 = (1794570752339828578451164 : Int) * 16119747694555247870566593 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G009082P02LogY ^ 2) * q11EdgeS001G009082P02LogH5)) = q11EdgeS001G009082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P02LogY ^ 2) 4 1 q11EdgeS001G009082P02LogH5 q11EdgeS001G009082P02LogH4 q11EdgeS001G009082P02LogH5_exact hBridge32
theorem q11EdgeS001G009082P02LogH3_exact : hsum (q11EdgeS001G009082P02LogY ^ 2) 3 3 = q11EdgeS001G009082P02LogH3 := by
  have hBridge1 : q11EdgeS001G009082P02LogY = N3.frac (-102288931469) (2096734324083) := rfl
  have hInt2 : (2096734324083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096734324083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4396294825787794873790889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102288931469 : Int) * (-102288931469 : Int) * (4396294825787794873790889 : Int) = (10463025501069778497961 : Int) * 2096734324083 * 2096734324083 := rfl
  have hBridge6 : (q11EdgeS001G009082P02LogY * q11EdgeS001G009082P02LogY) = N3.frac (10463025501069778497961) (4396294825787794873790889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P02LogY ^ 2) = (q11EdgeS001G009082P02LogY * q11EdgeS001G009082P02LogY) := pow_two q11EdgeS001G009082P02LogY
  have hBridge8 : (q11EdgeS001G009082P02LogY ^ 2) = N3.frac (10463025501069778497961) (4396294825787794873790889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P02LogH3 = N3.frac (10142657122770630102934072986673410851444602243915) (70867163382577971490537308045856860003582231171177) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P02LogH4 = N3.frac (1794570752339828578451164) (16119747694555247870566593) := rfl
  have hInt19 : (4396294825787794873790889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16119747694555247870566593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70867163382577971490537308045856860003582231171177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10463025501069778497961 : Int) * (1794570752339828578451164 : Int) * (70867163382577971490537308045856860003582231171177 : Int) = (18776639545205604285886122979573708075712076604 : Int) * 4396294825787794873790889 * 16119747694555247870566593 := rfl
  have hBridge23 : ((q11EdgeS001G009082P02LogY ^ 2) * q11EdgeS001G009082P02LogH4) = N3.frac (18776639545205604285886122979573708075712076604) (70867163382577971490537308045856860003582231171177) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70867163382577971490537308045856860003582231171177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (70867163382577971490537308045856860003582231171177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70867163382577971490537308045856860003582231171177 + (18776639545205604285886122979573708075712076604 : Int) * 7) * (70867163382577971490537308045856860003582231171177 : Int) = (10142657122770630102934072986673410851444602243915 : Int) * 7 * 70867163382577971490537308045856860003582231171177 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G009082P02LogY ^ 2) * q11EdgeS001G009082P02LogH4)) = N3.frac (10142657122770630102934072986673410851444602243915) (70867163382577971490537308045856860003582231171177) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70867163382577971490537308045856860003582231171177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (70867163382577971490537308045856860003582231171177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10142657122770630102934072986673410851444602243915 : Int) * 70867163382577971490537308045856860003582231171177 = (10142657122770630102934072986673410851444602243915 : Int) * 70867163382577971490537308045856860003582231171177 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G009082P02LogY ^ 2) * q11EdgeS001G009082P02LogH4)) = q11EdgeS001G009082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P02LogY ^ 2) 3 2 q11EdgeS001G009082P02LogH4 q11EdgeS001G009082P02LogH3 q11EdgeS001G009082P02LogH4_exact hBridge32
theorem q11EdgeS001G009082P02LogH2_exact : hsum (q11EdgeS001G009082P02LogY ^ 2) 2 4 = q11EdgeS001G009082P02LogH2 := by
  have hBridge1 : q11EdgeS001G009082P02LogY = N3.frac (-102288931469) (2096734324083) := rfl
  have hInt2 : (2096734324083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096734324083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4396294825787794873790889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102288931469 : Int) * (-102288931469 : Int) * (4396294825787794873790889 : Int) = (10463025501069778497961 : Int) * 2096734324083 * 2096734324083 := rfl
  have hBridge6 : (q11EdgeS001G009082P02LogY * q11EdgeS001G009082P02LogY) = N3.frac (10463025501069778497961) (4396294825787794873790889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P02LogY ^ 2) = (q11EdgeS001G009082P02LogY * q11EdgeS001G009082P02LogY) := pow_two q11EdgeS001G009082P02LogY
  have hBridge8 : (q11EdgeS001G009082P02LogY ^ 2) = N3.frac (10463025501069778497961) (4396294825787794873790889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P02LogH2 = N3.frac (312083558097706599905344016440503881919071953644310438308592155598522792928) (1557764718485429096278715136374502724562126442927898318804760866021310031765) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P02LogH3 = N3.frac (10142657122770630102934072986673410851444602243915) (70867163382577971490537308045856860003582231171177) := rfl
  have hInt19 : (4396294825787794873790889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (70867163382577971490537308045856860003582231171177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (311552943697085819255743027274900544912425288585579663760952173204262006353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10463025501069778497961 : Int) * (10142657122770630102934072986673410851444602243915 : Int) * (311552943697085819255743027274900544912425288585579663760952173204262006353 : Int) = (106122880124156129920197833120667401329333011746154909527996478852157315 : Int) * 4396294825787794873790889 * 70867163382577971490537308045856860003582231171177 := rfl
  have hBridge23 : ((q11EdgeS001G009082P02LogY ^ 2) * q11EdgeS001G009082P02LogH3) = N3.frac (106122880124156129920197833120667401329333011746154909527996478852157315) (311552943697085819255743027274900544912425288585579663760952173204262006353) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (311552943697085819255743027274900544912425288585579663760952173204262006353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1557764718485429096278715136374502724562126442927898318804760866021310031765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 311552943697085819255743027274900544912425288585579663760952173204262006353 + (106122880124156129920197833120667401329333011746154909527996478852157315 : Int) * 5) * (1557764718485429096278715136374502724562126442927898318804760866021310031765 : Int) = (312083558097706599905344016440503881919071953644310438308592155598522792928 : Int) * 5 * 311552943697085819255743027274900544912425288585579663760952173204262006353 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G009082P02LogY ^ 2) * q11EdgeS001G009082P02LogH3)) = N3.frac (312083558097706599905344016440503881919071953644310438308592155598522792928) (1557764718485429096278715136374502724562126442927898318804760866021310031765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1557764718485429096278715136374502724562126442927898318804760866021310031765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1557764718485429096278715136374502724562126442927898318804760866021310031765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (312083558097706599905344016440503881919071953644310438308592155598522792928 : Int) * 1557764718485429096278715136374502724562126442927898318804760866021310031765 = (312083558097706599905344016440503881919071953644310438308592155598522792928 : Int) * 1557764718485429096278715136374502724562126442927898318804760866021310031765 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G009082P02LogY ^ 2) * q11EdgeS001G009082P02LogH3)) = q11EdgeS001G009082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P02LogY ^ 2) 2 3 q11EdgeS001G009082P02LogH3 q11EdgeS001G009082P02LogH2 q11EdgeS001G009082P02LogH3_exact hBridge32
theorem q11EdgeS001G009082P02LogH1_exact : hsum (q11EdgeS001G009082P02LogY ^ 2) 1 5 = q11EdgeS001G009082P02LogH1 := by
  have hBridge1 : q11EdgeS001G009082P02LogY = N3.frac (-102288931469) (2096734324083) := rfl
  have hInt2 : (2096734324083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096734324083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4396294825787794873790889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102288931469 : Int) * (-102288931469 : Int) * (4396294825787794873790889 : Int) = (10463025501069778497961 : Int) * 2096734324083 * 2096734324083 := rfl
  have hBridge6 : (q11EdgeS001G009082P02LogY * q11EdgeS001G009082P02LogY) = N3.frac (10463025501069778497961) (4396294825787794873790889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P02LogY ^ 2) = (q11EdgeS001G009082P02LogY * q11EdgeS001G009082P02LogY) := pow_two q11EdgeS001G009082P02LogY
  have hBridge8 : (q11EdgeS001G009082P02LogY ^ 2) = N3.frac (10463025501069778497961) (4396294825787794873790889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P02LogH1 = N3.frac (2286062995450931840482904820869886121966380493875251843923371470564713439038640813394256275325749503) (6848392971672272833669670459384013285930982661866245694130111405192516304072861584459662010557589085) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P02LogH2 = N3.frac (312083558097706599905344016440503881919071953644310438308592155598522792928) (1557764718485429096278715136374502724562126442927898318804760866021310031765) := rfl
  have hInt19 : (4396294825787794873790889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1557764718485429096278715136374502724562126442927898318804760866021310031765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6848392971672272833669670459384013285930982661866245694130111405192516304072861584459662010557589085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10463025501069778497961 : Int) * (312083558097706599905344016440503881919071953644310438308592155598522792928 : Int) * (6848392971672272833669670459384013285930982661866245694130111405192516304072861584459662010557589085 : Int) = (3265338226840895926348001075215026656052939919836612546667668833874671014353618574368938473219808 : Int) * 4396294825787794873790889 * 1557764718485429096278715136374502724562126442927898318804760866021310031765 := rfl
  have hBridge23 : ((q11EdgeS001G009082P02LogY ^ 2) * q11EdgeS001G009082P02LogH2) = N3.frac (3265338226840895926348001075215026656052939919836612546667668833874671014353618574368938473219808) (6848392971672272833669670459384013285930982661866245694130111405192516304072861584459662010557589085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6848392971672272833669670459384013285930982661866245694130111405192516304072861584459662010557589085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6848392971672272833669670459384013285930982661866245694130111405192516304072861584459662010557589085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6848392971672272833669670459384013285930982661866245694130111405192516304072861584459662010557589085 + (3265338226840895926348001075215026656052939919836612546667668833874671014353618574368938473219808 : Int) * 3) * (6848392971672272833669670459384013285930982661866245694130111405192516304072861584459662010557589085 : Int) = (2286062995450931840482904820869886121966380493875251843923371470564713439038640813394256275325749503 : Int) * 3 * 6848392971672272833669670459384013285930982661866245694130111405192516304072861584459662010557589085 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G009082P02LogY ^ 2) * q11EdgeS001G009082P02LogH2)) = N3.frac (2286062995450931840482904820869886121966380493875251843923371470564713439038640813394256275325749503) (6848392971672272833669670459384013285930982661866245694130111405192516304072861584459662010557589085) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6848392971672272833669670459384013285930982661866245694130111405192516304072861584459662010557589085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6848392971672272833669670459384013285930982661866245694130111405192516304072861584459662010557589085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2286062995450931840482904820869886121966380493875251843923371470564713439038640813394256275325749503 : Int) * 6848392971672272833669670459384013285930982661866245694130111405192516304072861584459662010557589085 = (2286062995450931840482904820869886121966380493875251843923371470564713439038640813394256275325749503 : Int) * 6848392971672272833669670459384013285930982661866245694130111405192516304072861584459662010557589085 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G009082P02LogY ^ 2) * q11EdgeS001G009082P02LogH2)) = q11EdgeS001G009082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P02LogY ^ 2) 1 4 q11EdgeS001G009082P02LogH2 q11EdgeS001G009082P02LogH1 q11EdgeS001G009082P02LogH2_exact hBridge32
theorem q11EdgeS001G009082P02LogH0_exact : hsum (q11EdgeS001G009082P02LogY ^ 2) 0 6 = q11EdgeS001G009082P02LogH0 := by
  have hBridge1 : q11EdgeS001G009082P02LogY = N3.frac (-102288931469) (2096734324083) := rfl
  have hInt2 : (2096734324083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096734324083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4396294825787794873790889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102288931469 : Int) * (-102288931469 : Int) * (4396294825787794873790889 : Int) = (10463025501069778497961 : Int) * 2096734324083 * 2096734324083 := rfl
  have hBridge6 : (q11EdgeS001G009082P02LogY * q11EdgeS001G009082P02LogY) = N3.frac (10463025501069778497961) (4396294825787794873790889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P02LogY ^ 2) = (q11EdgeS001G009082P02LogY * q11EdgeS001G009082P02LogY) := pow_two q11EdgeS001G009082P02LogY
  have hBridge8 : (q11EdgeS001G009082P02LogY ^ 2) = N3.frac (10463025501069778497961) (4396294825787794873790889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P02LogH0 = N3.frac (30131473721742768596322279731335394791168475450090468511483901495396292743087825161343273913022744128388667310540948161109948) (30107554586324313531439027443640370649320076788299374843849531563376098707038007408160125920151283891763843305271642278846565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P02LogH1 = N3.frac (2286062995450931840482904820869886121966380493875251843923371470564713439038640813394256275325749503) (6848392971672272833669670459384013285930982661866245694130111405192516304072861584459662010557589085) := rfl
  have hInt19 : (4396294825787794873790889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6848392971672272833669670459384013285930982661866245694130111405192516304072861584459662010557589085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30107554586324313531439027443640370649320076788299374843849531563376098707038007408160125920151283891763843305271642278846565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10463025501069778497961 : Int) * (2286062995450931840482904820869886121966380493875251843923371470564713439038640813394256275325749503 : Int) * (30107554586324313531439027443640370649320076788299374843849531563376098707038007408160125920151283891763843305271642278846565 : Int) = (23919135418455064883252287695024141848398661791093667634369932020194036049817753183147992871460236624824005269305882263383 : Int) * 4396294825787794873790889 * 6848392971672272833669670459384013285930982661866245694130111405192516304072861584459662010557589085 := rfl
  have hBridge23 : ((q11EdgeS001G009082P02LogY ^ 2) * q11EdgeS001G009082P02LogH1) = N3.frac (23919135418455064883252287695024141848398661791093667634369932020194036049817753183147992871460236624824005269305882263383) (30107554586324313531439027443640370649320076788299374843849531563376098707038007408160125920151283891763843305271642278846565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30107554586324313531439027443640370649320076788299374843849531563376098707038007408160125920151283891763843305271642278846565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30107554586324313531439027443640370649320076788299374843849531563376098707038007408160125920151283891763843305271642278846565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 30107554586324313531439027443640370649320076788299374843849531563376098707038007408160125920151283891763843305271642278846565 + (23919135418455064883252287695024141848398661791093667634369932020194036049817753183147992871460236624824005269305882263383 : Int) * 1) * (30107554586324313531439027443640370649320076788299374843849531563376098707038007408160125920151283891763843305271642278846565 : Int) = (30131473721742768596322279731335394791168475450090468511483901495396292743087825161343273913022744128388667310540948161109948 : Int) * 1 * 30107554586324313531439027443640370649320076788299374843849531563376098707038007408160125920151283891763843305271642278846565 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G009082P02LogY ^ 2) * q11EdgeS001G009082P02LogH1)) = N3.frac (30131473721742768596322279731335394791168475450090468511483901495396292743087825161343273913022744128388667310540948161109948) (30107554586324313531439027443640370649320076788299374843849531563376098707038007408160125920151283891763843305271642278846565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30107554586324313531439027443640370649320076788299374843849531563376098707038007408160125920151283891763843305271642278846565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30107554586324313531439027443640370649320076788299374843849531563376098707038007408160125920151283891763843305271642278846565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30131473721742768596322279731335394791168475450090468511483901495396292743087825161343273913022744128388667310540948161109948 : Int) * 30107554586324313531439027443640370649320076788299374843849531563376098707038007408160125920151283891763843305271642278846565 = (30131473721742768596322279731335394791168475450090468511483901495396292743087825161343273913022744128388667310540948161109948 : Int) * 30107554586324313531439027443640370649320076788299374843849531563376098707038007408160125920151283891763843305271642278846565 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G009082P02LogY ^ 2) * q11EdgeS001G009082P02LogH1)) = q11EdgeS001G009082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P02LogY ^ 2) 0 5 q11EdgeS001G009082P02LogH1 q11EdgeS001G009082P02LogH0 q11EdgeS001G009082P02LogH1_exact hBridge32
theorem q11EdgeS001G009082P02LogP0_exact : (q11EdgeS001G009082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G009082P02LogP0 := by
  have hBridge1 : q11EdgeS001G009082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G009082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G009082P02LogP1_exact : (q11EdgeS001G009082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G009082P02LogP1 := by
  have hBridge1 : q11EdgeS001G009082P02LogP1 = N3.frac (10463025501069778497961) (4396294825787794873790889) := rfl
  have hBridge2 : q11EdgeS001G009082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G009082P02LogY = N3.frac (-102288931469) (2096734324083) := rfl
  have hInt4 : (2096734324083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096734324083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4396294825787794873790889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102288931469 : Int) * (-102288931469 : Int) * (4396294825787794873790889 : Int) = (10463025501069778497961 : Int) * 2096734324083 * 2096734324083 := rfl
  have hBridge8 : (q11EdgeS001G009082P02LogY * q11EdgeS001G009082P02LogY) = N3.frac (10463025501069778497961) (4396294825787794873790889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P02LogY ^ 2) = (q11EdgeS001G009082P02LogY * q11EdgeS001G009082P02LogY) := pow_two q11EdgeS001G009082P02LogY
  have hBridge10 : (q11EdgeS001G009082P02LogY ^ 2) = N3.frac (10463025501069778497961) (4396294825787794873790889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4396294825787794873790889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4396294825787794873790889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10463025501069778497961 : Int) * (4396294825787794873790889 : Int) = (10463025501069778497961 : Int) * 1 * 4396294825787794873790889 := rfl
  have hBridge15 : (q11EdgeS001G009082P02LogP0 * (q11EdgeS001G009082P02LogY ^ 2)) = N3.frac (10463025501069778497961) (4396294825787794873790889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4396294825787794873790889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4396294825787794873790889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10463025501069778497961 : Int) * 4396294825787794873790889 = (10463025501069778497961 : Int) * 4396294825787794873790889 := rfl
  have hBridge19 : (q11EdgeS001G009082P02LogP0 * (q11EdgeS001G009082P02LogY ^ 2)) = q11EdgeS001G009082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P02LogY ^ 2) 0 q11EdgeS001G009082P02LogP0 q11EdgeS001G009082P02LogP1 q11EdgeS001G009082P02LogP0_exact hBridge19
theorem q11EdgeS001G009082P02LogP2_exact : (q11EdgeS001G009082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G009082P02LogP2 := by
  have hBridge1 : q11EdgeS001G009082P02LogP2 = N3.frac (109474902636036489408179708045699693281157521) (19327408195248537679237447648870052728249699410321) := rfl
  have hBridge2 : q11EdgeS001G009082P02LogP1 = N3.frac (10463025501069778497961) (4396294825787794873790889) := rfl
  have hBridge3 : q11EdgeS001G009082P02LogY = N3.frac (-102288931469) (2096734324083) := rfl
  have hInt4 : (2096734324083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096734324083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4396294825787794873790889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102288931469 : Int) * (-102288931469 : Int) * (4396294825787794873790889 : Int) = (10463025501069778497961 : Int) * 2096734324083 * 2096734324083 := rfl
  have hBridge8 : (q11EdgeS001G009082P02LogY * q11EdgeS001G009082P02LogY) = N3.frac (10463025501069778497961) (4396294825787794873790889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P02LogY ^ 2) = (q11EdgeS001G009082P02LogY * q11EdgeS001G009082P02LogY) := pow_two q11EdgeS001G009082P02LogY
  have hBridge10 : (q11EdgeS001G009082P02LogY ^ 2) = N3.frac (10463025501069778497961) (4396294825787794873790889) := hBridge9.trans hBridge8
  have hInt11 : (4396294825787794873790889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4396294825787794873790889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19327408195248537679237447648870052728249699410321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10463025501069778497961 : Int) * (10463025501069778497961 : Int) * (19327408195248537679237447648870052728249699410321 : Int) = (109474902636036489408179708045699693281157521 : Int) * 4396294825787794873790889 * 4396294825787794873790889 := rfl
  have hBridge15 : (q11EdgeS001G009082P02LogP1 * (q11EdgeS001G009082P02LogY ^ 2)) = N3.frac (109474902636036489408179708045699693281157521) (19327408195248537679237447648870052728249699410321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19327408195248537679237447648870052728249699410321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19327408195248537679237447648870052728249699410321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (109474902636036489408179708045699693281157521 : Int) * 19327408195248537679237447648870052728249699410321 = (109474902636036489408179708045699693281157521 : Int) * 19327408195248537679237447648870052728249699410321 := rfl
  have hBridge19 : (q11EdgeS001G009082P02LogP1 * (q11EdgeS001G009082P02LogY ^ 2)) = q11EdgeS001G009082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P02LogY ^ 2) 1 q11EdgeS001G009082P02LogP1 q11EdgeS001G009082P02LogP2 q11EdgeS001G009082P02LogP1_exact hBridge19
theorem q11EdgeS001G009082P02LogP3_exact : (q11EdgeS001G009082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G009082P02LogP3 := by
  have hBridge1 : q11EdgeS001G009082P02LogP3 = N3.frac (1145438698007980904514670028974181030043217936363380596478818314681) (84968984644659768887929916529518330430661442341521726480259683601162365369) := rfl
  have hBridge2 : q11EdgeS001G009082P02LogP2 = N3.frac (109474902636036489408179708045699693281157521) (19327408195248537679237447648870052728249699410321) := rfl
  have hBridge3 : q11EdgeS001G009082P02LogY = N3.frac (-102288931469) (2096734324083) := rfl
  have hInt4 : (2096734324083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096734324083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4396294825787794873790889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102288931469 : Int) * (-102288931469 : Int) * (4396294825787794873790889 : Int) = (10463025501069778497961 : Int) * 2096734324083 * 2096734324083 := rfl
  have hBridge8 : (q11EdgeS001G009082P02LogY * q11EdgeS001G009082P02LogY) = N3.frac (10463025501069778497961) (4396294825787794873790889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P02LogY ^ 2) = (q11EdgeS001G009082P02LogY * q11EdgeS001G009082P02LogY) := pow_two q11EdgeS001G009082P02LogY
  have hBridge10 : (q11EdgeS001G009082P02LogY ^ 2) = N3.frac (10463025501069778497961) (4396294825787794873790889) := hBridge9.trans hBridge8
  have hInt11 : (19327408195248537679237447648870052728249699410321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4396294825787794873790889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (84968984644659768887929916529518330430661442341521726480259683601162365369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (109474902636036489408179708045699693281157521 : Int) * (10463025501069778497961 : Int) * (84968984644659768887929916529518330430661442341521726480259683601162365369 : Int) = (1145438698007980904514670028974181030043217936363380596478818314681 : Int) * 19327408195248537679237447648870052728249699410321 * 4396294825787794873790889 := rfl
  have hBridge15 : (q11EdgeS001G009082P02LogP2 * (q11EdgeS001G009082P02LogY ^ 2)) = N3.frac (1145438698007980904514670028974181030043217936363380596478818314681) (84968984644659768887929916529518330430661442341521726480259683601162365369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (84968984644659768887929916529518330430661442341521726480259683601162365369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (84968984644659768887929916529518330430661442341521726480259683601162365369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1145438698007980904514670028974181030043217936363380596478818314681 : Int) * 84968984644659768887929916529518330430661442341521726480259683601162365369 = (1145438698007980904514670028974181030043217936363380596478818314681 : Int) * 84968984644659768887929916529518330430661442341521726480259683601162365369 := rfl
  have hBridge19 : (q11EdgeS001G009082P02LogP2 * (q11EdgeS001G009082P02LogY ^ 2)) = q11EdgeS001G009082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P02LogY ^ 2) 2 q11EdgeS001G009082P02LogP2 q11EdgeS001G009082P02LogP3 q11EdgeS001G009082P02LogP2_exact hBridge19
theorem q11EdgeS001G009082P02LogP4_exact : (q11EdgeS001G009082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G009082P02LogP4 := by
  have hBridge1 : q11EdgeS001G009082P02LogP4 = N3.frac (11984754307169669097311438932064668826243999102197161946040877613559609867731657614865441) (373548707545760336381982025057309815596235417919977037861642440283228162040337904606890655121323041) := rfl
  have hBridge2 : q11EdgeS001G009082P02LogP3 = N3.frac (1145438698007980904514670028974181030043217936363380596478818314681) (84968984644659768887929916529518330430661442341521726480259683601162365369) := rfl
  have hBridge3 : q11EdgeS001G009082P02LogY = N3.frac (-102288931469) (2096734324083) := rfl
  have hInt4 : (2096734324083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096734324083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4396294825787794873790889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102288931469 : Int) * (-102288931469 : Int) * (4396294825787794873790889 : Int) = (10463025501069778497961 : Int) * 2096734324083 * 2096734324083 := rfl
  have hBridge8 : (q11EdgeS001G009082P02LogY * q11EdgeS001G009082P02LogY) = N3.frac (10463025501069778497961) (4396294825787794873790889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P02LogY ^ 2) = (q11EdgeS001G009082P02LogY * q11EdgeS001G009082P02LogY) := pow_two q11EdgeS001G009082P02LogY
  have hBridge10 : (q11EdgeS001G009082P02LogY ^ 2) = N3.frac (10463025501069778497961) (4396294825787794873790889) := hBridge9.trans hBridge8
  have hInt11 : (84968984644659768887929916529518330430661442341521726480259683601162365369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4396294825787794873790889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (373548707545760336381982025057309815596235417919977037861642440283228162040337904606890655121323041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1145438698007980904514670028974181030043217936363380596478818314681 : Int) * (10463025501069778497961 : Int) * (373548707545760336381982025057309815596235417919977037861642440283228162040337904606890655121323041 : Int) = (11984754307169669097311438932064668826243999102197161946040877613559609867731657614865441 : Int) * 84968984644659768887929916529518330430661442341521726480259683601162365369 * 4396294825787794873790889 := rfl
  have hBridge15 : (q11EdgeS001G009082P02LogP3 * (q11EdgeS001G009082P02LogY ^ 2)) = N3.frac (11984754307169669097311438932064668826243999102197161946040877613559609867731657614865441) (373548707545760336381982025057309815596235417919977037861642440283228162040337904606890655121323041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (373548707545760336381982025057309815596235417919977037861642440283228162040337904606890655121323041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (373548707545760336381982025057309815596235417919977037861642440283228162040337904606890655121323041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11984754307169669097311438932064668826243999102197161946040877613559609867731657614865441 : Int) * 373548707545760336381982025057309815596235417919977037861642440283228162040337904606890655121323041 = (11984754307169669097311438932064668826243999102197161946040877613559609867731657614865441 : Int) * 373548707545760336381982025057309815596235417919977037861642440283228162040337904606890655121323041 := rfl
  have hBridge19 : (q11EdgeS001G009082P02LogP3 * (q11EdgeS001G009082P02LogY ^ 2)) = q11EdgeS001G009082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P02LogY ^ 2) 3 q11EdgeS001G009082P02LogP3 q11EdgeS001G009082P02LogP4 q11EdgeS001G009082P02LogP3_exact hBridge19
theorem q11EdgeS001G009082P02LogP5_exact : (q11EdgeS001G009082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G009082P02LogP5 := by
  have hBridge1 : q11EdgeS001G009082P02LogP5 = N3.frac (125396789939972113052887160807984627462213751165722217725893638954566021600267990432445414817184979298107865801) (1642230250163144374442128769653111126326549642998147718755428994365969020383891313172370504735524575914391453014816851573449) := rfl
  have hBridge2 : q11EdgeS001G009082P02LogP4 = N3.frac (11984754307169669097311438932064668826243999102197161946040877613559609867731657614865441) (373548707545760336381982025057309815596235417919977037861642440283228162040337904606890655121323041) := rfl
  have hBridge3 : q11EdgeS001G009082P02LogY = N3.frac (-102288931469) (2096734324083) := rfl
  have hInt4 : (2096734324083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096734324083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4396294825787794873790889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102288931469 : Int) * (-102288931469 : Int) * (4396294825787794873790889 : Int) = (10463025501069778497961 : Int) * 2096734324083 * 2096734324083 := rfl
  have hBridge8 : (q11EdgeS001G009082P02LogY * q11EdgeS001G009082P02LogY) = N3.frac (10463025501069778497961) (4396294825787794873790889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P02LogY ^ 2) = (q11EdgeS001G009082P02LogY * q11EdgeS001G009082P02LogY) := pow_two q11EdgeS001G009082P02LogY
  have hBridge10 : (q11EdgeS001G009082P02LogY ^ 2) = N3.frac (10463025501069778497961) (4396294825787794873790889) := hBridge9.trans hBridge8
  have hInt11 : (373548707545760336381982025057309815596235417919977037861642440283228162040337904606890655121323041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4396294825787794873790889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1642230250163144374442128769653111126326549642998147718755428994365969020383891313172370504735524575914391453014816851573449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11984754307169669097311438932064668826243999102197161946040877613559609867731657614865441 : Int) * (10463025501069778497961 : Int) * (1642230250163144374442128769653111126326549642998147718755428994365969020383891313172370504735524575914391453014816851573449 : Int) = (125396789939972113052887160807984627462213751165722217725893638954566021600267990432445414817184979298107865801 : Int) * 373548707545760336381982025057309815596235417919977037861642440283228162040337904606890655121323041 * 4396294825787794873790889 := rfl
  have hBridge15 : (q11EdgeS001G009082P02LogP4 * (q11EdgeS001G009082P02LogY ^ 2)) = N3.frac (125396789939972113052887160807984627462213751165722217725893638954566021600267990432445414817184979298107865801) (1642230250163144374442128769653111126326549642998147718755428994365969020383891313172370504735524575914391453014816851573449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1642230250163144374442128769653111126326549642998147718755428994365969020383891313172370504735524575914391453014816851573449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1642230250163144374442128769653111126326549642998147718755428994365969020383891313172370504735524575914391453014816851573449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (125396789939972113052887160807984627462213751165722217725893638954566021600267990432445414817184979298107865801 : Int) * 1642230250163144374442128769653111126326549642998147718755428994365969020383891313172370504735524575914391453014816851573449 = (125396789939972113052887160807984627462213751165722217725893638954566021600267990432445414817184979298107865801 : Int) * 1642230250163144374442128769653111126326549642998147718755428994365969020383891313172370504735524575914391453014816851573449 := rfl
  have hBridge19 : (q11EdgeS001G009082P02LogP4 * (q11EdgeS001G009082P02LogY ^ 2)) = q11EdgeS001G009082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P02LogY ^ 2) 4 q11EdgeS001G009082P02LogP4 q11EdgeS001G009082P02LogP5 q11EdgeS001G009082P02LogP4_exact hBridge19
theorem q11EdgeS001G009082P02LogP6_exact : (q11EdgeS001G009082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G009082P02LogP6 := by
  have hBridge1 : q11EdgeS001G009082P02LogP6 = N3.frac (1312029810894218477752355614612488669788730426799711467988562881537989931734414867638574574950173651316324422190261638225953140131761) (7219728351544427591750647364075169860916011169939844838673247570519398714239839655322515723820250952423410205903901142815597196688425590051050506161) := rfl
  have hBridge2 : q11EdgeS001G009082P02LogP5 = N3.frac (125396789939972113052887160807984627462213751165722217725893638954566021600267990432445414817184979298107865801) (1642230250163144374442128769653111126326549642998147718755428994365969020383891313172370504735524575914391453014816851573449) := rfl
  have hBridge3 : q11EdgeS001G009082P02LogY = N3.frac (-102288931469) (2096734324083) := rfl
  have hInt4 : (2096734324083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096734324083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4396294825787794873790889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102288931469 : Int) * (-102288931469 : Int) * (4396294825787794873790889 : Int) = (10463025501069778497961 : Int) * 2096734324083 * 2096734324083 := rfl
  have hBridge8 : (q11EdgeS001G009082P02LogY * q11EdgeS001G009082P02LogY) = N3.frac (10463025501069778497961) (4396294825787794873790889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P02LogY ^ 2) = (q11EdgeS001G009082P02LogY * q11EdgeS001G009082P02LogY) := pow_two q11EdgeS001G009082P02LogY
  have hBridge10 : (q11EdgeS001G009082P02LogY ^ 2) = N3.frac (10463025501069778497961) (4396294825787794873790889) := hBridge9.trans hBridge8
  have hInt11 : (1642230250163144374442128769653111126326549642998147718755428994365969020383891313172370504735524575914391453014816851573449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4396294825787794873790889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7219728351544427591750647364075169860916011169939844838673247570519398714239839655322515723820250952423410205903901142815597196688425590051050506161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (125396789939972113052887160807984627462213751165722217725893638954566021600267990432445414817184979298107865801 : Int) * (10463025501069778497961 : Int) * (7219728351544427591750647364075169860916011169939844838673247570519398714239839655322515723820250952423410205903901142815597196688425590051050506161 : Int) = (1312029810894218477752355614612488669788730426799711467988562881537989931734414867638574574950173651316324422190261638225953140131761 : Int) * 1642230250163144374442128769653111126326549642998147718755428994365969020383891313172370504735524575914391453014816851573449 * 4396294825787794873790889 := rfl
  have hBridge15 : (q11EdgeS001G009082P02LogP5 * (q11EdgeS001G009082P02LogY ^ 2)) = N3.frac (1312029810894218477752355614612488669788730426799711467988562881537989931734414867638574574950173651316324422190261638225953140131761) (7219728351544427591750647364075169860916011169939844838673247570519398714239839655322515723820250952423410205903901142815597196688425590051050506161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7219728351544427591750647364075169860916011169939844838673247570519398714239839655322515723820250952423410205903901142815597196688425590051050506161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7219728351544427591750647364075169860916011169939844838673247570519398714239839655322515723820250952423410205903901142815597196688425590051050506161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1312029810894218477752355614612488669788730426799711467988562881537989931734414867638574574950173651316324422190261638225953140131761 : Int) * 7219728351544427591750647364075169860916011169939844838673247570519398714239839655322515723820250952423410205903901142815597196688425590051050506161 = (1312029810894218477752355614612488669788730426799711467988562881537989931734414867638574574950173651316324422190261638225953140131761 : Int) * 7219728351544427591750647364075169860916011169939844838673247570519398714239839655322515723820250952423410205903901142815597196688425590051050506161 := rfl
  have hBridge19 : (q11EdgeS001G009082P02LogP5 * (q11EdgeS001G009082P02LogY ^ 2)) = q11EdgeS001G009082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P02LogY ^ 2) 5 q11EdgeS001G009082P02LogP5 q11EdgeS001G009082P02LogP6 q11EdgeS001G009082P02LogP5_exact hBridge19
def q11EdgeS001G009082P02LogPositive : QI := ⟨((1416882456359 : Rat) / 1099511627776), ((1416882456361 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G009082P02LogPositive_exact : logPos q11EdgeS001G009082P02LogArgument q11EdgeS001G009082P02LogK = q11EdgeS001G009082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G009082P02LogArgument q11EdgeS001G009082P02LogK q11EdgeS001G009082P02LogDown q11EdgeS001G009082P02LogUp q11EdgeS001G009082P02LogY q11EdgeS001G009082P02LogH0 q11EdgeS001G009082P02LogP6 q11EdgeS001G009082P02LogPositive
    q11EdgeS001G009082P02LogDown_exact q11EdgeS001G009082P02LogUp_exact q11EdgeS001G009082P02LogY_exact q11EdgeS001G009082P02LogH0_exact q11EdgeS001G009082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P02LogDown = N3.frac (997222696307) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G009082P02LogUp = N3.frac (249305674077) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G009082P02LogY = N3.frac (-102288931469) (2096734324083) := rfl
  have hBridge7 : q11EdgeS001G009082P02LogH0 = N3.frac (30131473721742768596322279731335394791168475450090468511483901495396292743087825161343273913022744128388667310540948161109948) (30107554586324313531439027443640370649320076788299374843849531563376098707038007408160125920151283891763843305271642278846565) := rfl
  have hBridge8 : q11EdgeS001G009082P02LogP6 = N3.frac (1312029810894218477752355614612488669788730426799711467988562881537989931734414867638574574950173651316324422190261638225953140131761) (7219728351544427591750647364075169860916011169939844838673247570519398714239839655322515723820250952423410205903901142815597196688425590051050506161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (997222696307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 997222696306 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G009082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2096734324083 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2096734324082 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-102288931469 : Int) * 1 < (0 : Int) * 2096734324083 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102288931468 rfl
  have hBridge16 : q11EdgeS001G009082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G009082P02LogY) = N3.frac (102288931469) (2096734324083) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-102288931469) (2096734324083))
  have hInt18 : (2096734324083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (30107554586324313531439027443640370649320076788299374843849531563376098707038007408160125920151283891763843305271642278846565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (63127543115348736207770779977368179930333723028236547196270301232291558600018826697939768319820570659902107723337061504244718274141324895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-102288931469 : Int) * (30131473721742768596322279731335394791168475450090468511483901495396292743087825161343273913022744128388667310540948161109948 : Int) * (63127543115348736207770779977368179930333723028236547196270301232291558600018826697939768319820570659902107723337061504244718274141324895 : Int) = (-3082116250583320432195534996876413929647891751747512863421279239559338007394372571376896013273278940787070527924163587770057041946153612 : Int) * 2096734324083 * 30107554586324313531439027443640370649320076788299374843849531563376098707038007408160125920151283891763843305271642278846565 := rfl
  have hBridge22 : (q11EdgeS001G009082P02LogY * q11EdgeS001G009082P02LogH0) = N3.frac (-3082116250583320432195534996876413929647891751747512863421279239559338007394372571376896013273278940787070527924163587770057041946153612) (63127543115348736207770779977368179930333723028236547196270301232291558600018826697939768319820570659902107723337061504244718274141324895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (63127543115348736207770779977368179930333723028236547196270301232291558600018826697939768319820570659902107723337061504244718274141324895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (63127543115348736207770779977368179930333723028236547196270301232291558600018826697939768319820570659902107723337061504244718274141324895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3082116250583320432195534996876413929647891751747512863421279239559338007394372571376896013273278940787070527924163587770057041946153612 : Int) * (63127543115348736207770779977368179930333723028236547196270301232291558600018826697939768319820570659902107723337061504244718274141324895 : Int) = (-6164232501166640864391069993752827859295783503495025726842558479118676014788745142753792026546557881574141055848327175540114083892307224 : Int) * 1 * 63127543115348736207770779977368179930333723028236547196270301232291558600018826697939768319820570659902107723337061504244718274141324895 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G009082P02LogY * q11EdgeS001G009082P02LogH0)) = N3.frac (-6164232501166640864391069993752827859295783503495025726842558479118676014788745142753792026546557881574141055848327175540114083892307224) (63127543115348736207770779977368179930333723028236547196270301232291558600018826697939768319820570659902107723337061504244718274141324895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2096734324083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7219728351544427591750647364075169860916011169939844838673247570519398714239839655322515723820250952423410205903901142815597196688425590051050506161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15137852245238377195734429067591836894731145799636298615585447923267513340341249466852954699555393383316935988901760018734312439708495635505129832499579362175363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (102288931469 : Int) * (1312029810894218477752355614612488669788730426799711467988562881537989931734414867638574574950173651316324422190261638225953140131761 : Int) * (15137852245238377195734429067591836894731145799636298615585447923267513340341249466852954699555393383316935988901760018734312439708495635505129832499579362175363 : Int) = (134206127411843743479124204616414228535558417335430807338055495865436617447193550704696860557924116709145010462390695591674191488143054559286909 : Int) * 2096734324083 * 7219728351544427591750647364075169860916011169939844838673247570519398714239839655322515723820250952423410205903901142815597196688425590051050506161 := rfl
  have hBridge32 : ((-q11EdgeS001G009082P02LogY) * q11EdgeS001G009082P02LogP6) = N3.frac (134206127411843743479124204616414228535558417335430807338055495865436617447193550704696860557924116709145010462390695591674191488143054559286909) (15137852245238377195734429067591836894731145799636298615585447923267513340341249466852954699555393383316935988901760018734312439708495635505129832499579362175363) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2096734324083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2096734324083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4396294825787794873790889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-102288931469 : Int) * (-102288931469 : Int) * (4396294825787794873790889 : Int) = (10463025501069778497961 : Int) * 2096734324083 * 2096734324083 := rfl
  have hBridge37 : (q11EdgeS001G009082P02LogY * q11EdgeS001G009082P02LogY) = N3.frac (10463025501069778497961) (4396294825787794873790889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G009082P02LogY ^ 2) = (q11EdgeS001G009082P02LogY * q11EdgeS001G009082P02LogY) := pow_two q11EdgeS001G009082P02LogY
  have hBridge39 : (q11EdgeS001G009082P02LogY ^ 2) = N3.frac (10463025501069778497961) (4396294825787794873790889) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4396294825787794873790889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4396294825787794873790889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4396294825787794873790889 - (10463025501069778497961 : Int) * 1) * (4396294825787794873790889 : Int) = (4385831800286725095292928 : Int) * 1 * 4396294825787794873790889 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G009082P02LogY ^ 2)) = N3.frac (4385831800286725095292928) (4396294825787794873790889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15137852245238377195734429067591836894731145799636298615585447923267513340341249466852954699555393383316935988901760018734312439708495635505129832499579362175363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4396294825787794873790889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15101824694687334881738688067229483731291870655309709978720585656547347216898683549300421662511450563841725067264018060753282418733303395709425377739222366027776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4385831800286725095292928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (134206127411843743479124204616414228535558417335430807338055495865436617447193550704696860557924116709145010462390695591674191488143054559286909 : Int) * 4396294825787794873790889 * (15101824694687334881738688067229483731291870655309709978720585656547347216898683549300421662511450563841725067264018060753282418733303395709425377739222366027776 : Int) = (134206127411843743479124204616414228535558417335430807338055495865436617447193550704696860557924116709145010462390695591674191488143054559286909 : Int) * 15137852245238377195734429067591836894731145799636298615585447923267513340341249466852954699555393383316935988901760018734312439708495635505129832499579362175363 * (4385831800286725095292928 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G009082P02LogY) * q11EdgeS001G009082P02LogP6) / ((1 : Rat) - (q11EdgeS001G009082P02LogY ^ 2))) = N3.frac (134206127411843743479124204616414228535558417335430807338055495865436617447193550704696860557924116709145010462390695591674191488143054559286909) (15101824694687334881738688067229483731291870655309709978720585656547347216898683549300421662511450563841725067264018060753282418733303395709425377739222366027776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15101824694687334881738688067229483731291870655309709978720585656547347216898683549300421662511450563841725067264018060753282418733303395709425377739222366027776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7550912347343667440869344033614741865645935327654854989360292828273673608449341774650210831255725281920862533632009030376641209366651697854712688869611183013888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (134206127411843743479124204616414228535558417335430807338055495865436617447193550704696860557924116709145010462390695591674191488143054559286909 : Int) * (7550912347343667440869344033614741865645935327654854989360292828273673608449341774650210831255725281920862533632009030376641209366651697854712688869611183013888 : Int) = (134206127411843743479124204616414228535558417335430807338055495865436617447193550704696860557924116709145010462390695591674191488143054559286909 : Int) * 1 * 15101824694687334881738688067229483731291870655309709978720585656547347216898683549300421662511450563841725067264018060753282418733303395709425377739222366027776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G009082P02LogY) * q11EdgeS001G009082P02LogP6) / ((1 : Rat) - (q11EdgeS001G009082P02LogY ^ 2)))) = N3.frac (134206127411843743479124204616414228535558417335430807338055495865436617447193550704696860557924116709145010462390695591674191488143054559286909) (7550912347343667440869344033614741865645935327654854989360292828273673608449341774650210831255725281920862533632009030376641209366651697854712688869611183013888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G009082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G009082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G009082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G009082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((249305674077 : Int) * 1099511627776 - (997222696307 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G009082P02LogUp - q11EdgeS001G009082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (997222696307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (997222696307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (997222696307 : Int) = (1 : Int) * 1099511627776 * (997222696307 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G009082P02LogUp - q11EdgeS001G009082P02LogDown) / q11EdgeS001G009082P02LogDown) = N3.frac (1) (997222696307) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (63127543115348736207770779977368179930333723028236547196270301232291558600018826697939768319820570659902107723337061504244718274141324895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7550912347343667440869344033614741865645935327654854989360292828273673608449341774650210831255725281920862533632009030376641209366651697854712688869611183013888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (415300179103901709247813921848810802610526443021017024414816105555052048464713797605761595719064890505647439349760496670715266515165843382009197887828615065763840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-6164232501166640864391069993752827859295783503495025726842558479118676014788745142753792026546557881574141055848327175540114083892307224 : Int) * 7550912347343667440869344033614741865645935327654854989360292828273673608449341774650210831255725281920862533632009030376641209366651697854712688869611183013888 - (134206127411843743479124204616414228535558417335430807338055495865436617447193550704696860557924116709145010462390695591674191488143054559286909 : Int) * 63127543115348736207770779977368179930333723028236547196270301232291558600018826697939768319820570659902107723337061504244718274141324895) * (415300179103901709247813921848810802610526443021017024414816105555052048464713797605761595719064890505647439349760496670715266515165843382009197887828615065763840 : Int) = (-40552930391966453511632924789509052154021477734506299693579522335814142741510237992970340382037156041047664218368534634280490077940420244501128093273488836547803 : Int) * 63127543115348736207770779977368179930333723028236547196270301232291558600018826697939768319820570659902107723337061504244718274141324895 * 7550912347343667440869344033614741865645935327654854989360292828273673608449341774650210831255725281920862533632009030376641209366651697854712688869611183013888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G009082P02LogY * q11EdgeS001G009082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082P02LogY) * q11EdgeS001G009082P02LogP6) / ((1 : Rat) - (q11EdgeS001G009082P02LogY ^ 2))))) = N3.frac (-40552930391966453511632924789509052154021477734506299693579522335814142741510237992970340382037156041047664218368534634280490077940420244501128093273488836547803) (415300179103901709247813921848810802610526443021017024414816105555052048464713797605761595719064890505647439349760496670715266515165843382009197887828615065763840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G009082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (415300179103901709247813921848810802610526443021017024414816105555052048464713797605761595719064890505647439349760496670715266515165843382009197887828615065763840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (39606111441030665325909988579636650334408420850850775186044321589951710554572467575622710773378838587345832762695359866210486079708656633568687237532483584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-40552930391966453511632924789509052154021477734506299693579522335814142741510237992970340382037156041047664218368534634280490077940420244501128093273488836547803 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 415300179103901709247813921848810802610526443021017024414816105555052048464713797605761595719064890505647439349760496670715266515165843382009197887828615065763840) * (39606111441030665325909988579636650334408420850850775186044321589951710554572467575622710773378838587345832762695359866210486079708656633568687237532483584000000000000000000000 : Int) = (51038300139603911837721908393137246114060387609374775283240312688090980216972948289137473838931772912468322233278128745685732483309303230638681735798362442074965565345176924181 : Int) * 415300179103901709247813921848810802610526443021017024414816105555052048464713797605761595719064890505647439349760496670715266515165843382009197887828615065763840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G009082P02LogY * q11EdgeS001G009082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082P02LogY) * q11EdgeS001G009082P02LogP6) / ((1 : Rat) - (q11EdgeS001G009082P02LogY ^ 2))))) + ((q11EdgeS001G009082P02LogK : Rat) * L2.lo)) = N3.frac (51038300139603911837721908393137246114060387609374775283240312688090980216972948289137473838931772912468322233278128745685732483309303230638681735798362442074965565345176924181) (39606111441030665325909988579636650334408420850850775186044321589951710554572467575622710773378838587345832762695359866210486079708656633568687237532483584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (63127543115348736207770779977368179930333723028236547196270301232291558600018826697939768319820570659902107723337061504244718274141324895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7550912347343667440869344033614741865645935327654854989360292828273673608449341774650210831255725281920862533632009030376641209366651697854712688869611183013888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (415300179103901709247813921848810802610526443021017024414816105555052048464713797605761595719064890505647439349760496670715266515165843382009197887828615065763840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-6164232501166640864391069993752827859295783503495025726842558479118676014788745142753792026546557881574141055848327175540114083892307224 : Int) * 7550912347343667440869344033614741865645935327654854989360292828273673608449341774650210831255725281920862533632009030376641209366651697854712688869611183013888 + (134206127411843743479124204616414228535558417335430807338055495865436617447193550704696860557924116709145010462390695591674191488143054559286909 : Int) * 63127543115348736207770779977368179930333723028236547196270301232291558600018826697939768319820570659902107723337061504244718274141324895) * (415300179103901709247813921848810802610526443021017024414816105555052048464713797605761595719064890505647439349760496670715266515165843382009197887828615065763840 : Int) = (-40552930391966438748958909486697269450358969928941160782153615438425335555405692794942421190746578524393002846715696628329339214963905160340064397537487314987813 : Int) * 63127543115348736207770779977368179930333723028236547196270301232291558600018826697939768319820570659902107723337061504244718274141324895 * 7550912347343667440869344033614741865645935327654854989360292828273673608449341774650210831255725281920862533632009030376641209366651697854712688869611183013888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G009082P02LogY * q11EdgeS001G009082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082P02LogY) * q11EdgeS001G009082P02LogP6) / ((1 : Rat) - (q11EdgeS001G009082P02LogY ^ 2))))) = N3.frac (-40552930391966438748958909486697269450358969928941160782153615438425335555405692794942421190746578524393002846715696628329339214963905160340064397537487314987813) (415300179103901709247813921848810802610526443021017024414816105555052048464713797605761595719064890505647439349760496670715266515165843382009197887828615065763840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (415300179103901709247813921848810802610526443021017024414816105555052048464713797605761595719064890505647439349760496670715266515165843382009197887828615065763840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (997222696307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (415300179103901709247813921848810802610526443021017024414816105555052048464713797605761595719064890505647439349760496670715266515165843382009197887828615065763840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-40552930391966438748958909486697269450358969928941160782153615438425335555405692794942421190746578524393002846715696628329339214963905160340064397537487314987813 : Int) * 997222696307 + (1 : Int) * 415300179103901709247813921848810802610526443021017024414816105555052048464713797605761595719064890505647439349760496670715266515165843382009197887828615065763840) * (415300179103901709247813921848810802610526443021017024414816105555052048464713797605761595719064890505647439349760496670715266515165843382009197887828615065763840 : Int) = (-40552930391549981942829369220231006572559738513207154665639519226314065508221676293196836439665194114007421453452587470595141411220460736401754428273662981286693 : Int) * 415300179103901709247813921848810802610526443021017024414816105555052048464713797605761595719064890505647439349760496670715266515165843382009197887828615065763840 * 997222696307 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G009082P02LogY * q11EdgeS001G009082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082P02LogY) * q11EdgeS001G009082P02LogP6) / ((1 : Rat) - (q11EdgeS001G009082P02LogY ^ 2))))) + ((q11EdgeS001G009082P02LogUp - q11EdgeS001G009082P02LogDown) / q11EdgeS001G009082P02LogDown)) = N3.frac (-40552930391549981942829369220231006572559738513207154665639519226314065508221676293196836439665194114007421453452587470595141411220460736401754428273662981286693) (415300179103901709247813921848810802610526443021017024414816105555052048464713797605761595719064890505647439349760496670715266515165843382009197887828615065763840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G009082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (415300179103901709247813921848810802610526443021017024414816105555052048464713797605761595719064890505647439349760496670715266515165843382009197887828615065763840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (39606111441030665325909988579636650334408420850850775186044321589951710554572467575622710773378838587345832762695359866210486079708656633568687237532483584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-40552930391549981942829369220231006572559738513207154665639519226314065508221676293196836439665194114007421453452587470595141411220460736401754428273662981286693 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 415300179103901709247813921848810802610526443021017024414816105555052048464713797605761595719064890505647439349760496670715266515165843382009197887828615065763840) * (39606111441030665325909988579636650334408420850850775186044321589951710554572467575622710773378838587345832762695359866210486079708656633568687237532483584000000000000000000000 : Int) = (51038300139643629661669257553091874963085862831485215216364955632001780319408841720885254451810704866113243150441412756067110995254978174700037726974029016746246273255300485099 : Int) * 415300179103901709247813921848810802610526443021017024414816105555052048464713797605761595719064890505647439349760496670715266515165843382009197887828615065763840 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G009082P02LogY * q11EdgeS001G009082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082P02LogY) * q11EdgeS001G009082P02LogP6) / ((1 : Rat) - (q11EdgeS001G009082P02LogY ^ 2))))) + ((q11EdgeS001G009082P02LogUp - q11EdgeS001G009082P02LogDown) / q11EdgeS001G009082P02LogDown)) + ((q11EdgeS001G009082P02LogK : Rat) * L2.hi)) = N3.frac (51038300139643629661669257553091874963085862831485215216364955632001780319408841720885254451810704866113243150441412756067110995254978174700037726974029016746246273255300485099) (39606111441030665325909988579636650334408420850850775186044321589951710554572467575622710773378838587345832762695359866210486079708656633568687237532483584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (39606111441030665325909988579636650334408420850850775186044321589951710554572467575622710773378838587345832762695359866210486079708656633568687237532483584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1416882456359 : Int) * 39606111441030665325909988579636650334408420850850775186044321589951710554572467575622710773378838587345832762695359866210486079708656633568687237532483584000000000000000000000 ≤ (51038300139603911837721908393137246114060387609374775283240312688090980216972948289137473838931772912468322233278128745685732483309303230638681735798362442074965565345176924181 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20122882971417151306275408725085228857481288748004064451623805590916059127230130073267872284492245717106304860437738521313068357011162176419221049303989115823575216964245651456 rfl
  have hInt115 : (51038300139603911837721908393137246114060387609374775283240312688090980216972948289137473838931772912468322233278128745685732483309303230638681735798362442074965565345176924181 : Int) * 1099511627776 < ((1416882456359 : Int)+1) * 39606111441030665325909988579636650334408420850850775186044321589951710554572467575622710773378838587345832762695359866210486079708656633568687237532483584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19483228469613514019634579854551421476927132102846710734420515999035651427342337502354838488886592870239527902257621344897417722697494457149466188228494468176424783035754348543 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G009082P02LogY * q11EdgeS001G009082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082P02LogY) * q11EdgeS001G009082P02LogP6) / ((1 : Rat) - (q11EdgeS001G009082P02LogY ^ 2))))) + ((q11EdgeS001G009082P02LogK : Rat) * L2.lo))) = N3.frac (1416882456359) 1099511627776 := root129_rdn_cert (1416882456359 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (39606111441030665325909988579636650334408420850850775186044321589951710554572467575622710773378838587345832762695359866210486079708656633568687237532483584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1416882456361 : Int)-1) * 39606111441030665325909988579636650334408420850850775186044321589951710554572467575622710773378838587345832762695359866210486079708656633568687237532483584000000000000000000000 < (51038300139643629661669257553091874963085862831485215216364955632001780319408841720885254451810704866113243150441412756067110995254978174700037726974029016746246273255300485099 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24186980790456954562305580243378191277677824810502034423735971976801078402526680839494543479580181074753730733965148883280300905181775818217581290425608804709130791203922509823 rfl
  have hInt119 : (51038300139643629661669257553091874963085862831485215216364955632001780319408841720885254451810704866113243150441412756067110995254978174700037726974029016746246273255300485099 : Int) * 1099511627776 ≤ (1416882456361 : Int) * 39606111441030665325909988579636650334408420850850775186044321589951710554572467575622710773378838587345832762695359866210486079708656633568687237532483584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15419130650573710763604408336258459056730596040348740762308349613150632152045786736128167293798657512592102028730210982930185174526880815351105947106874779290869208796077490176 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G009082P02LogY * q11EdgeS001G009082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082P02LogY) * q11EdgeS001G009082P02LogP6) / ((1 : Rat) - (q11EdgeS001G009082P02LogY ^ 2))))) + ((q11EdgeS001G009082P02LogUp - q11EdgeS001G009082P02LogDown) / q11EdgeS001G009082P02LogDown)) + ((q11EdgeS001G009082P02LogK : Rat) * L2.hi))) = N3.frac (1416882456361) 1099511627776 := root129_rup_cert (1416882456361 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G009082P02LogPositive.lo = N3.frac (1416882456359) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G009082P02LogPositive.hi = N3.frac (1416882456361) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1416882456359 : Int) * 1099511627776 = (1416882456359 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G009082P02LogY * q11EdgeS001G009082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082P02LogY) * q11EdgeS001G009082P02LogP6) / ((1 : Rat) - (q11EdgeS001G009082P02LogY ^ 2))))) + ((q11EdgeS001G009082P02LogK : Rat) * L2.lo))) = q11EdgeS001G009082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1416882456361 : Int) * 1099511627776 = (1416882456361 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G009082P02LogY * q11EdgeS001G009082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082P02LogY) * q11EdgeS001G009082P02LogP6) / ((1 : Rat) - (q11EdgeS001G009082P02LogY ^ 2))))) + ((q11EdgeS001G009082P02LogUp - q11EdgeS001G009082P02LogDown) / q11EdgeS001G009082P02LogDown)) + ((q11EdgeS001G009082P02LogK : Rat) * L2.hi))) = q11EdgeS001G009082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G009082P02LogValue : QI := ⟨((1416882456359 : Rat) / 1099511627776), ((1416882456361 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G009082P02LogValue_exact : logI q11EdgeS001G009082P02LogArgument = q11EdgeS001G009082P02LogValue := by
  refine q11LogI082_exact q11EdgeS001G009082P02LogArgument q11EdgeS001G009082P02LogK q11EdgeS001G009082P02LogPositive q11EdgeS001G009082P02LogValue q11EdgeS001G009082P02LogK_exact q11EdgeS001G009082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P02LogArgument = N3.frac (90958780546724564186604028376368533619556441) (25072192307138922358311448679890686025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25072192307138922358311448679890686025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25072192307138922358311448679890686024999999 rfl
  have hInt7 : (0 : Int) * 25072192307138922358311448679890686025000000 < (90958780546724564186604028376368533619556441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90958780546724564186604028376368533619556440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G009082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G009082P02LogPositive.lo = N3.frac (1416882456359) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G009082P02LogPositive.hi = N3.frac (1416882456361) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G009082P02LogValue.lo = N3.frac (1416882456359) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G009082P02LogValue.hi = N3.frac (1416882456361) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1416882456359 : Int) * 1099511627776 = (1416882456359 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G009082P02LogPositive.lo = q11EdgeS001G009082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1416882456361 : Int) * 1099511627776 = (1416882456361 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G009082P02LogPositive.hi = q11EdgeS001G009082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G009082P02AtanMagnitude : Rat := ((9527309439972259418021 : Rat) / 434919971650000000000)
def q11EdgeS001G009082P02AtanReduced : Rat := ((434919971650000000000 : Rat) / 9527309439972259418021)
def q11EdgeS001G009082P02AtanRatio : Rat := ((434919971650000000000 : Rat) / 9527309439972259418021)
def q11EdgeS001G009082P02AtanDown : Rat := ((25096254561 : Rat) / 549755813888)
def q11EdgeS001G009082P02AtanUp : Rat := ((50192509123 : Rat) / 1099511627776)
def q11EdgeS001G009082P02AtanIndex : Nat := 0
theorem q11EdgeS001G009082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G009082P02AtanArgument = q11EdgeS001G009082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G009082P02AtanArgument = N3.frac (9527309439972259418021) (434919971650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt5 : (0 : Int) * 434919971650000000000 ≤ (9527309439972259418021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9527309439972259418021 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G009082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G009082P02AtanMagnitude = N3.frac (9527309439972259418021) (434919971650000000000) := rfl
  have hInt8 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9527309439972259418021 : Int) * 434919971650000000000 = (9527309439972259418021 : Int) * 434919971650000000000 := rfl
  have hBridge11 : q11EdgeS001G009082P02AtanArgument = q11EdgeS001G009082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G009082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G009082P02AtanMagnitude = q11EdgeS001G009082P02AtanReduced := by
  have hBridge1 : q11EdgeS001G009082P02AtanMagnitude = N3.frac (9527309439972259418021) (434919971650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt5 : (1 : Int) * 434919971650000000000 < (9527309439972259418021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9092389468322259418020 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G009082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (434919971650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9527309439972259418021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9527309439972259418021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 434919971650000000000 * (9527309439972259418021 : Int) = (434919971650000000000 : Int) * 1 * (9527309439972259418021 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G009082P02AtanMagnitude) = N3.frac (434919971650000000000) (9527309439972259418021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G009082P02AtanReduced = N3.frac (434919971650000000000) (9527309439972259418021) := rfl
  have hInt14 : (9527309439972259418021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9527309439972259418021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (434919971650000000000 : Int) * 9527309439972259418021 = (434919971650000000000 : Int) * 9527309439972259418021 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G009082P02AtanMagnitude) = q11EdgeS001G009082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G009082P02AtanIndex_exact : atIdx q11EdgeS001G009082P02AtanReduced = q11EdgeS001G009082P02AtanIndex := by
  have hBridge1 : q11EdgeS001G009082P02AtanReduced = N3.frac (434919971650000000000) (9527309439972259418021) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9527309439972259418021 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9527309439972259418020 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (434919971650000000000 : Int) * 8 < (1 : Int) * 9527309439972259418021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6047949666772259418020 rfl
  have hBridge13 : q11EdgeS001G009082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G009082P02AtanIndex]
theorem q11EdgeS001G009082P02AtanRatio_exact : (q11EdgeS001G009082P02AtanReduced - (q11EdgeS001G009082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G009082P02AtanReduced * ((q11EdgeS001G009082P02AtanIndex : Rat) / 4)) = q11EdgeS001G009082P02AtanRatio := by
  have hBridge1 : q11EdgeS001G009082P02AtanReduced = N3.frac (434919971650000000000) (9527309439972259418021) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G009082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G009082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G009082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G009082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9527309439972259418021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9527309439972259418021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((434919971650000000000 : Int) * 1 - (0 : Int) * 9527309439972259418021) * (9527309439972259418021 : Int) = (434919971650000000000 : Int) * 9527309439972259418021 * 1 := rfl
  have hBridge16 : (q11EdgeS001G009082P02AtanReduced - ((q11EdgeS001G009082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (434919971650000000000) (9527309439972259418021) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9527309439972259418021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (434919971650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9527309439972259418021 * 1 := rfl
  have hBridge22 : (q11EdgeS001G009082P02AtanReduced * ((q11EdgeS001G009082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G009082P02AtanReduced * ((q11EdgeS001G009082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9527309439972259418021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9527309439972259418021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (434919971650000000000 : Int) * 1 * (9527309439972259418021 : Int) = (434919971650000000000 : Int) * 9527309439972259418021 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G009082P02AtanReduced - ((q11EdgeS001G009082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G009082P02AtanReduced * ((q11EdgeS001G009082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (434919971650000000000) (9527309439972259418021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G009082P02AtanRatio = N3.frac (434919971650000000000) (9527309439972259418021) := rfl
  have hInt35 : (9527309439972259418021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9527309439972259418021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (434919971650000000000 : Int) * 9527309439972259418021 = (434919971650000000000 : Int) * 9527309439972259418021 := rfl
  have hBridge38 : ((q11EdgeS001G009082P02AtanReduced - ((q11EdgeS001G009082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G009082P02AtanReduced * ((q11EdgeS001G009082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G009082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G009082P02AtanDown_exact : rdn q11EdgeS001G009082P02AtanRatio = q11EdgeS001G009082P02AtanDown := by
  have hBridge1 : q11EdgeS001G009082P02AtanRatio = N3.frac (434919971650000000000) (9527309439972259418021) := rfl
  have hInt2 : 0 < (9527309439972259418021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (50192509122 : Int) * 9527309439972259418021 ≤ (434919971650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7258930284430546312438 rfl
  have hInt4 : (434919971650000000000 : Int) * 1099511627776 < ((50192509122 : Int)+1) * 9527309439972259418021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2268379155541713105582 rfl
  have hBridge5 : (rdn q11EdgeS001G009082P02AtanRatio) = N3.frac (50192509122) 1099511627776 := root129_rdn_cert (50192509122 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G009082P02AtanDown = N3.frac (25096254561) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50192509122 : Int) * 549755813888 = (25096254561 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G009082P02AtanRatio) = q11EdgeS001G009082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G009082P02AtanUp_exact : rup q11EdgeS001G009082P02AtanRatio = q11EdgeS001G009082P02AtanUp := by
  have hBridge1 : q11EdgeS001G009082P02AtanRatio = N3.frac (434919971650000000000) (9527309439972259418021) := rfl
  have hInt2 : 0 < (9527309439972259418021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((50192509123 : Int)-1) * 9527309439972259418021 < (434919971650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7258930284430546312437 rfl
  have hInt4 : (434919971650000000000 : Int) * 1099511627776 ≤ (50192509123 : Int) * 9527309439972259418021 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2268379155541713105583 rfl
  have hBridge5 : (rup q11EdgeS001G009082P02AtanRatio) = N3.frac (50192509123) 1099511627776 := root129_rup_cert (50192509123 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G009082P02AtanUp = N3.frac (50192509123) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50192509123 : Int) * 1099511627776 = (50192509123 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G009082P02AtanRatio) = q11EdgeS001G009082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G009082P02AtanH0 : Rat := ((138598839595274670309077731414654390984372248084247530978606471115532788172485688130299453107965157405630697058698174779 : Rat) / (55 * 2 ^ 390))
def q11EdgeS001G009082P02AtanH1 : Rat := ((458330530394859674944772459902450922979968343450637459670107617369159212140775213406410854997263 : Rat) / (165 * 2 ^ 312))
def q11EdgeS001G009082P02AtanH2 : Rat := ((303225546344690441594492012834968577703670028806120458225974591683612859 : Rat) / (55 * 2 ^ 234))
def q11EdgeS001G009082P02AtanH3 : Rat := ((1003156585136314407075280956469312515811384664711 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G009082P02AtanH4 : Rat := ((3318877606003315610717495 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G009082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G009082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G009082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G009082P02AtanP1 : Rat := ((629821992990513302721 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G009082P02AtanP2 : Rat := ((396675742854542187825595083331263386003841 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G009082P02AtanP3 : Rat := ((249835106935640127148513142728661605177272969655478034901751361 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G009082P02AtanP4 : Rat := ((157351644969202877582284943317716096735309447368294691515673728334335761331266753281 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G009082P02AtanP5 : Rat := ((99103526634839032558034213516697151583638543085834606704150023356400033188389631496784987307025972977601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G009082P02AtanP6 : Rat := ((62417580657542737563426965042502443204872577508941167755167017654460123023394755527756888186678438367183193343364065065352321 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G009082P02AtanH6_exact : hsum (-q11EdgeS001G009082P02AtanDown ^ 2) 6 0 = q11EdgeS001G009082P02AtanH6 := by
  have hBridge1 : q11EdgeS001G009082P02AtanDown = N3.frac (25096254561) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25096254561 : Int) * (25096254561 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (629821992990513302721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G009082P02AtanDown * q11EdgeS001G009082P02AtanDown) = N3.frac (629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P02AtanDown ^ 2) = (q11EdgeS001G009082P02AtanDown * q11EdgeS001G009082P02AtanDown) := pow_two q11EdgeS001G009082P02AtanDown
  have hBridge8 : (q11EdgeS001G009082P02AtanDown ^ 2) = N3.frac (629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P02AtanDown ^ 2)) = N3.frac (-629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G009082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G009082P02AtanH5_exact : hsum (-q11EdgeS001G009082P02AtanDown ^ 2) 5 1 = q11EdgeS001G009082P02AtanH5 := by
  have hBridge1 : q11EdgeS001G009082P02AtanDown = N3.frac (25096254561) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25096254561 : Int) * (25096254561 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (629821992990513302721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G009082P02AtanDown * q11EdgeS001G009082P02AtanDown) = N3.frac (629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P02AtanDown ^ 2) = (q11EdgeS001G009082P02AtanDown * q11EdgeS001G009082P02AtanDown) := pow_two q11EdgeS001G009082P02AtanDown
  have hBridge8 : (q11EdgeS001G009082P02AtanDown ^ 2) = N3.frac (629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P02AtanDown ^ 2)) = N3.frac (-629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-629821992990513302721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P02AtanDown ^ 2)) * q11EdgeS001G009082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G009082P02AtanDown ^ 2)) * q11EdgeS001G009082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G009082P02AtanDown ^ 2)) * q11EdgeS001G009082P02AtanH6)) = q11EdgeS001G009082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P02AtanDown ^ 2) 5 0 q11EdgeS001G009082P02AtanH6 q11EdgeS001G009082P02AtanH5 q11EdgeS001G009082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d66efa15e971c704 : q11EdgeS001G009082P02AtanH4 = N3.frac (3318877606003315610717495) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G009082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P02AtanH4_exact : hsum (-q11EdgeS001G009082P02AtanDown ^ 2) 4 2 = q11EdgeS001G009082P02AtanH4 := by
  have hBridge1 : q11EdgeS001G009082P02AtanDown = N3.frac (25096254561) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25096254561 : Int) * (25096254561 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (629821992990513302721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G009082P02AtanDown * q11EdgeS001G009082P02AtanDown) = N3.frac (629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P02AtanDown ^ 2) = (q11EdgeS001G009082P02AtanDown * q11EdgeS001G009082P02AtanDown) := pow_two q11EdgeS001G009082P02AtanDown
  have hBridge8 : (q11EdgeS001G009082P02AtanDown ^ 2) = N3.frac (629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P02AtanDown ^ 2)) = N3.frac (-629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P02AtanH4 = N3.frac (3318877606003315610717495) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d66efa15e971c704
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-629821992990513302721 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-629821992990513302721 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P02AtanDown ^ 2)) * q11EdgeS001G009082P02AtanH5) = N3.frac (-629821992990513302721) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-629821992990513302721 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3318877606003315610717495 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G009082P02AtanDown ^ 2)) * q11EdgeS001G009082P02AtanH5)) = N3.frac (3318877606003315610717495) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3318877606003315610717495 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3318877606003315610717495 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G009082P02AtanDown ^ 2)) * q11EdgeS001G009082P02AtanH5)) = q11EdgeS001G009082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P02AtanDown ^ 2) 4 1 q11EdgeS001G009082P02AtanH5 q11EdgeS001G009082P02AtanH4 q11EdgeS001G009082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fb2b13eb51eb8c88 : q11EdgeS001G009082P02AtanH3 = N3.frac (1003156585136314407075280956469312515811384664711) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G009082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P02AtanH3_exact : hsum (-q11EdgeS001G009082P02AtanDown ^ 2) 3 3 = q11EdgeS001G009082P02AtanH3 := by
  have hBridge1 : q11EdgeS001G009082P02AtanDown = N3.frac (25096254561) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25096254561 : Int) * (25096254561 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (629821992990513302721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G009082P02AtanDown * q11EdgeS001G009082P02AtanDown) = N3.frac (629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P02AtanDown ^ 2) = (q11EdgeS001G009082P02AtanDown * q11EdgeS001G009082P02AtanDown) := pow_two q11EdgeS001G009082P02AtanDown
  have hBridge8 : (q11EdgeS001G009082P02AtanDown ^ 2) = N3.frac (629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P02AtanDown ^ 2)) = N3.frac (-629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P02AtanH3 = N3.frac (1003156585136314407075280956469312515811384664711) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fb2b13eb51eb8c88
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P02AtanH4 = N3.frac (3318877606003315610717495) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d66efa15e971c704
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-629821992990513302721 : Int) * (3318877606003315610717495 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-232255789811621312821766574733151457438422655 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P02AtanDown ^ 2)) * q11EdgeS001G009082P02AtanH4) = N3.frac (-232255789811621312821766574733151457438422655) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-232255789811621312821766574733151457438422655 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003156585136314407075280956469312515811384664711 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G009082P02AtanDown ^ 2)) * q11EdgeS001G009082P02AtanH4)) = N3.frac (1003156585136314407075280956469312515811384664711) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003156585136314407075280956469312515811384664711 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003156585136314407075280956469312515811384664711 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G009082P02AtanDown ^ 2)) * q11EdgeS001G009082P02AtanH4)) = q11EdgeS001G009082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P02AtanDown ^ 2) 3 2 q11EdgeS001G009082P02AtanH4 q11EdgeS001G009082P02AtanH3 q11EdgeS001G009082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9fe50b751ed30c91 : q11EdgeS001G009082P02AtanH2 = N3.frac (303225546344690441594492012834968577703670028806120458225974591683612859) (((55 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G009082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P02AtanH2_exact : hsum (-q11EdgeS001G009082P02AtanDown ^ 2) 2 4 = q11EdgeS001G009082P02AtanH2 := by
  have hBridge1 : q11EdgeS001G009082P02AtanDown = N3.frac (25096254561) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25096254561 : Int) * (25096254561 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (629821992990513302721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G009082P02AtanDown * q11EdgeS001G009082P02AtanDown) = N3.frac (629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P02AtanDown ^ 2) = (q11EdgeS001G009082P02AtanDown * q11EdgeS001G009082P02AtanDown) := pow_two q11EdgeS001G009082P02AtanDown
  have hBridge8 : (q11EdgeS001G009082P02AtanDown ^ 2) = N3.frac (629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P02AtanDown ^ 2)) = N3.frac (-629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P02AtanH2 = N3.frac (303225546344690441594492012834968577703670028806120458225974591683612859) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9fe50b751ed30c91
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P02AtanH3 = N3.frac (1003156585136314407075280956469312515811384664711) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fb2b13eb51eb8c88
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-629821992990513302721 : Int) * (1003156585136314407075280956469312515811384664711 : Int) * (((11 * 2 ^ 234 : Nat) : Int) : Int) = (-90258582818873010527449021044108440835753193875310040235294832711233 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P02AtanDown ^ 2)) * q11EdgeS001G009082P02AtanH3) = N3.frac (-90258582818873010527449021044108440835753193875310040235294832711233) (((11 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 234 : Nat) : Int) + (-90258582818873010527449021044108440835753193875310040235294832711233 : Int) * 5) * (((55 * 2 ^ 234 : Nat) : Int) : Int) = (303225546344690441594492012834968577703670028806120458225974591683612859 : Int) * 5 * ((11 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G009082P02AtanDown ^ 2)) * q11EdgeS001G009082P02AtanH3)) = N3.frac (303225546344690441594492012834968577703670028806120458225974591683612859) (((55 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (303225546344690441594492012834968577703670028806120458225974591683612859 : Int) * ((55 * 2 ^ 234 : Nat) : Int) = (303225546344690441594492012834968577703670028806120458225974591683612859 : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G009082P02AtanDown ^ 2)) * q11EdgeS001G009082P02AtanH3)) = q11EdgeS001G009082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P02AtanDown ^ 2) 2 3 q11EdgeS001G009082P02AtanH3 q11EdgeS001G009082P02AtanH2 q11EdgeS001G009082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_43063e9395ee0f07 : q11EdgeS001G009082P02AtanH1 = N3.frac (458330530394859674944772459902450922979968343450637459670107617369159212140775213406410854997263) (((165 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G009082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P02AtanH1_exact : hsum (-q11EdgeS001G009082P02AtanDown ^ 2) 1 5 = q11EdgeS001G009082P02AtanH1 := by
  have hBridge1 : q11EdgeS001G009082P02AtanDown = N3.frac (25096254561) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25096254561 : Int) * (25096254561 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (629821992990513302721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G009082P02AtanDown * q11EdgeS001G009082P02AtanDown) = N3.frac (629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P02AtanDown ^ 2) = (q11EdgeS001G009082P02AtanDown * q11EdgeS001G009082P02AtanDown) := pow_two q11EdgeS001G009082P02AtanDown
  have hBridge8 : (q11EdgeS001G009082P02AtanDown ^ 2) = N3.frac (629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P02AtanDown ^ 2)) = N3.frac (-629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P02AtanH1 = N3.frac (458330530394859674944772459902450922979968343450637459670107617369159212140775213406410854997263) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_43063e9395ee0f07
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P02AtanH2 = N3.frac (303225546344690441594492012834968577703670028806120458225974591683612859) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9fe50b751ed30c91
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-629821992990513302721 : Int) * (303225546344690441594492012834968577703670028806120458225974591683612859 : Int) * (((55 * 2 ^ 312 : Nat) : Int) : Int) = (-190978117924450189927661594137929713902152091474886291067367687131935689969759920861635289339 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P02AtanDown ^ 2)) * q11EdgeS001G009082P02AtanH2) = N3.frac (-190978117924450189927661594137929713902152091474886291067367687131935689969759920861635289339) (((55 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 312 : Nat) : Int) + (-190978117924450189927661594137929713902152091474886291067367687131935689969759920861635289339 : Int) * 3) * (((165 * 2 ^ 312 : Nat) : Int) : Int) = (458330530394859674944772459902450922979968343450637459670107617369159212140775213406410854997263 : Int) * 3 * ((55 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G009082P02AtanDown ^ 2)) * q11EdgeS001G009082P02AtanH2)) = N3.frac (458330530394859674944772459902450922979968343450637459670107617369159212140775213406410854997263) (((165 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (458330530394859674944772459902450922979968343450637459670107617369159212140775213406410854997263 : Int) * ((165 * 2 ^ 312 : Nat) : Int) = (458330530394859674944772459902450922979968343450637459670107617369159212140775213406410854997263 : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G009082P02AtanDown ^ 2)) * q11EdgeS001G009082P02AtanH2)) = q11EdgeS001G009082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P02AtanDown ^ 2) 1 4 q11EdgeS001G009082P02AtanH2 q11EdgeS001G009082P02AtanH1 q11EdgeS001G009082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e9ad5d401e4d816a : q11EdgeS001G009082P02AtanH0 = N3.frac (138598839595274670309077731414654390984372248084247530978606471115532788172485688130299453107965157405630697058698174779) (((55 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G009082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P02AtanH0_exact : hsum (-q11EdgeS001G009082P02AtanDown ^ 2) 0 6 = q11EdgeS001G009082P02AtanH0 := by
  have hBridge1 : q11EdgeS001G009082P02AtanDown = N3.frac (25096254561) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25096254561 : Int) * (25096254561 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (629821992990513302721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G009082P02AtanDown * q11EdgeS001G009082P02AtanDown) = N3.frac (629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P02AtanDown ^ 2) = (q11EdgeS001G009082P02AtanDown * q11EdgeS001G009082P02AtanDown) := pow_two q11EdgeS001G009082P02AtanDown
  have hBridge8 : (q11EdgeS001G009082P02AtanDown ^ 2) = N3.frac (629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P02AtanDown ^ 2)) = N3.frac (-629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P02AtanH0 = N3.frac (138598839595274670309077731414654390984372248084247530978606471115532788172485688130299453107965157405630697058698174779) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e9ad5d401e4d816a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P02AtanH1 = N3.frac (458330530394859674944772459902450922979968343450637459670107617369159212140775213406410854997263) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_43063e9395ee0f07
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-629821992990513302721 : Int) * (458330530394859674944772459902450922979968343450637459670107617369159212140775213406410854997263 : Int) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (-96222216033896518144489737851129609508434147790841292571521667412152463184493221878764109229745650008633467181817541 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P02AtanDown ^ 2)) * q11EdgeS001G009082P02AtanH1) = N3.frac (-96222216033896518144489737851129609508434147790841292571521667412152463184493221878764109229745650008633467181817541) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 390 : Nat) : Int) + (-96222216033896518144489737851129609508434147790841292571521667412152463184493221878764109229745650008633467181817541 : Int) * 1) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (138598839595274670309077731414654390984372248084247530978606471115532788172485688130299453107965157405630697058698174779 : Int) * 1 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G009082P02AtanDown ^ 2)) * q11EdgeS001G009082P02AtanH1)) = N3.frac (138598839595274670309077731414654390984372248084247530978606471115532788172485688130299453107965157405630697058698174779) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (138598839595274670309077731414654390984372248084247530978606471115532788172485688130299453107965157405630697058698174779 : Int) * ((55 * 2 ^ 390 : Nat) : Int) = (138598839595274670309077731414654390984372248084247530978606471115532788172485688130299453107965157405630697058698174779 : Int) * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G009082P02AtanDown ^ 2)) * q11EdgeS001G009082P02AtanH1)) = q11EdgeS001G009082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P02AtanDown ^ 2) 0 5 q11EdgeS001G009082P02AtanH1 q11EdgeS001G009082P02AtanH0 q11EdgeS001G009082P02AtanH1_exact hBridge33
theorem q11EdgeS001G009082P02AtanP0_exact : (q11EdgeS001G009082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G009082P02AtanP0 := by
  have hBridge1 : q11EdgeS001G009082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G009082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e50135beb445a4ac : q11EdgeS001G009082P02AtanP1 = N3.frac (629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G009082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P02AtanP1_exact : (q11EdgeS001G009082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G009082P02AtanP1 := by
  have hBridge1 : q11EdgeS001G009082P02AtanP1 = N3.frac (629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e50135beb445a4ac
  have hBridge2 : q11EdgeS001G009082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G009082P02AtanDown = N3.frac (25096254561) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25096254561 : Int) * (25096254561 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (629821992990513302721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G009082P02AtanDown * q11EdgeS001G009082P02AtanDown) = N3.frac (629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P02AtanDown ^ 2) = (q11EdgeS001G009082P02AtanDown * q11EdgeS001G009082P02AtanDown) := pow_two q11EdgeS001G009082P02AtanDown
  have hBridge10 : (q11EdgeS001G009082P02AtanDown ^ 2) = N3.frac (629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (629821992990513302721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (629821992990513302721 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P02AtanP0 * (q11EdgeS001G009082P02AtanDown ^ 2)) = N3.frac (629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (629821992990513302721 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (629821992990513302721 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P02AtanP0 * (q11EdgeS001G009082P02AtanDown ^ 2)) = q11EdgeS001G009082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P02AtanDown ^ 2) 0 q11EdgeS001G009082P02AtanP0 q11EdgeS001G009082P02AtanP1 q11EdgeS001G009082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2022cd7d1e51c9d9 : q11EdgeS001G009082P02AtanP2 = N3.frac (396675742854542187825595083331263386003841) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G009082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P02AtanP2_exact : (q11EdgeS001G009082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G009082P02AtanP2 := by
  have hBridge1 : q11EdgeS001G009082P02AtanP2 = N3.frac (396675742854542187825595083331263386003841) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2022cd7d1e51c9d9
  have hBridge2 : q11EdgeS001G009082P02AtanP1 = N3.frac (629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e50135beb445a4ac
  have hBridge3 : q11EdgeS001G009082P02AtanDown = N3.frac (25096254561) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25096254561 : Int) * (25096254561 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (629821992990513302721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G009082P02AtanDown * q11EdgeS001G009082P02AtanDown) = N3.frac (629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P02AtanDown ^ 2) = (q11EdgeS001G009082P02AtanDown * q11EdgeS001G009082P02AtanDown) := pow_two q11EdgeS001G009082P02AtanDown
  have hBridge10 : (q11EdgeS001G009082P02AtanDown ^ 2) = N3.frac (629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (629821992990513302721 : Int) * (629821992990513302721 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (396675742854542187825595083331263386003841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P02AtanP1 * (q11EdgeS001G009082P02AtanDown ^ 2)) = N3.frac (396675742854542187825595083331263386003841) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (396675742854542187825595083331263386003841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (396675742854542187825595083331263386003841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P02AtanP1 * (q11EdgeS001G009082P02AtanDown ^ 2)) = q11EdgeS001G009082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P02AtanDown ^ 2) 1 q11EdgeS001G009082P02AtanP1 q11EdgeS001G009082P02AtanP2 q11EdgeS001G009082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6e701cd0f7b45d4f : q11EdgeS001G009082P02AtanP3 = N3.frac (249835106935640127148513142728661605177272969655478034901751361) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G009082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P02AtanP3_exact : (q11EdgeS001G009082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G009082P02AtanP3 := by
  have hBridge1 : q11EdgeS001G009082P02AtanP3 = N3.frac (249835106935640127148513142728661605177272969655478034901751361) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6e701cd0f7b45d4f
  have hBridge2 : q11EdgeS001G009082P02AtanP2 = N3.frac (396675742854542187825595083331263386003841) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2022cd7d1e51c9d9
  have hBridge3 : q11EdgeS001G009082P02AtanDown = N3.frac (25096254561) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25096254561 : Int) * (25096254561 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (629821992990513302721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G009082P02AtanDown * q11EdgeS001G009082P02AtanDown) = N3.frac (629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P02AtanDown ^ 2) = (q11EdgeS001G009082P02AtanDown * q11EdgeS001G009082P02AtanDown) := pow_two q11EdgeS001G009082P02AtanDown
  have hBridge10 : (q11EdgeS001G009082P02AtanDown ^ 2) = N3.frac (629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (396675742854542187825595083331263386003841 : Int) * (629821992990513302721 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (249835106935640127148513142728661605177272969655478034901751361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P02AtanP2 * (q11EdgeS001G009082P02AtanDown ^ 2)) = N3.frac (249835106935640127148513142728661605177272969655478034901751361) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (249835106935640127148513142728661605177272969655478034901751361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (249835106935640127148513142728661605177272969655478034901751361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P02AtanP2 * (q11EdgeS001G009082P02AtanDown ^ 2)) = q11EdgeS001G009082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P02AtanDown ^ 2) 2 q11EdgeS001G009082P02AtanP2 q11EdgeS001G009082P02AtanP3 q11EdgeS001G009082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b9b140952eeba90a : q11EdgeS001G009082P02AtanP4 = N3.frac (157351644969202877582284943317716096735309447368294691515673728334335761331266753281) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G009082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P02AtanP4_exact : (q11EdgeS001G009082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G009082P02AtanP4 := by
  have hBridge1 : q11EdgeS001G009082P02AtanP4 = N3.frac (157351644969202877582284943317716096735309447368294691515673728334335761331266753281) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b9b140952eeba90a
  have hBridge2 : q11EdgeS001G009082P02AtanP3 = N3.frac (249835106935640127148513142728661605177272969655478034901751361) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6e701cd0f7b45d4f
  have hBridge3 : q11EdgeS001G009082P02AtanDown = N3.frac (25096254561) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25096254561 : Int) * (25096254561 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (629821992990513302721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G009082P02AtanDown * q11EdgeS001G009082P02AtanDown) = N3.frac (629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P02AtanDown ^ 2) = (q11EdgeS001G009082P02AtanDown * q11EdgeS001G009082P02AtanDown) := pow_two q11EdgeS001G009082P02AtanDown
  have hBridge10 : (q11EdgeS001G009082P02AtanDown ^ 2) = N3.frac (629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (249835106935640127148513142728661605177272969655478034901751361 : Int) * (629821992990513302721 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (157351644969202877582284943317716096735309447368294691515673728334335761331266753281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P02AtanP3 * (q11EdgeS001G009082P02AtanDown ^ 2)) = N3.frac (157351644969202877582284943317716096735309447368294691515673728334335761331266753281) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (157351644969202877582284943317716096735309447368294691515673728334335761331266753281 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (157351644969202877582284943317716096735309447368294691515673728334335761331266753281 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P02AtanP3 * (q11EdgeS001G009082P02AtanDown ^ 2)) = q11EdgeS001G009082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P02AtanDown ^ 2) 3 q11EdgeS001G009082P02AtanP3 q11EdgeS001G009082P02AtanP4 q11EdgeS001G009082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ab5f9d087e3a22bf : q11EdgeS001G009082P02AtanP5 = N3.frac (99103526634839032558034213516697151583638543085834606704150023356400033188389631496784987307025972977601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G009082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P02AtanP5_exact : (q11EdgeS001G009082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G009082P02AtanP5 := by
  have hBridge1 : q11EdgeS001G009082P02AtanP5 = N3.frac (99103526634839032558034213516697151583638543085834606704150023356400033188389631496784987307025972977601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ab5f9d087e3a22bf
  have hBridge2 : q11EdgeS001G009082P02AtanP4 = N3.frac (157351644969202877582284943317716096735309447368294691515673728334335761331266753281) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b9b140952eeba90a
  have hBridge3 : q11EdgeS001G009082P02AtanDown = N3.frac (25096254561) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25096254561 : Int) * (25096254561 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (629821992990513302721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G009082P02AtanDown * q11EdgeS001G009082P02AtanDown) = N3.frac (629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P02AtanDown ^ 2) = (q11EdgeS001G009082P02AtanDown * q11EdgeS001G009082P02AtanDown) := pow_two q11EdgeS001G009082P02AtanDown
  have hBridge10 : (q11EdgeS001G009082P02AtanDown ^ 2) = N3.frac (629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (157351644969202877582284943317716096735309447368294691515673728334335761331266753281 : Int) * (629821992990513302721 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (99103526634839032558034213516697151583638543085834606704150023356400033188389631496784987307025972977601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P02AtanP4 * (q11EdgeS001G009082P02AtanDown ^ 2)) = N3.frac (99103526634839032558034213516697151583638543085834606704150023356400033188389631496784987307025972977601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (99103526634839032558034213516697151583638543085834606704150023356400033188389631496784987307025972977601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (99103526634839032558034213516697151583638543085834606704150023356400033188389631496784987307025972977601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P02AtanP4 * (q11EdgeS001G009082P02AtanDown ^ 2)) = q11EdgeS001G009082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P02AtanDown ^ 2) 4 q11EdgeS001G009082P02AtanP4 q11EdgeS001G009082P02AtanP5 q11EdgeS001G009082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d39c81452476e58e : q11EdgeS001G009082P02AtanP6 = N3.frac (62417580657542737563426965042502443204872577508941167755167017654460123023394755527756888186678438367183193343364065065352321) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G009082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P02AtanP6_exact : (q11EdgeS001G009082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G009082P02AtanP6 := by
  have hBridge1 : q11EdgeS001G009082P02AtanP6 = N3.frac (62417580657542737563426965042502443204872577508941167755167017654460123023394755527756888186678438367183193343364065065352321) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d39c81452476e58e
  have hBridge2 : q11EdgeS001G009082P02AtanP5 = N3.frac (99103526634839032558034213516697151583638543085834606704150023356400033188389631496784987307025972977601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ab5f9d087e3a22bf
  have hBridge3 : q11EdgeS001G009082P02AtanDown = N3.frac (25096254561) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25096254561 : Int) * (25096254561 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (629821992990513302721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G009082P02AtanDown * q11EdgeS001G009082P02AtanDown) = N3.frac (629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P02AtanDown ^ 2) = (q11EdgeS001G009082P02AtanDown * q11EdgeS001G009082P02AtanDown) := pow_two q11EdgeS001G009082P02AtanDown
  have hBridge10 : (q11EdgeS001G009082P02AtanDown ^ 2) = N3.frac (629821992990513302721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (99103526634839032558034213516697151583638543085834606704150023356400033188389631496784987307025972977601 : Int) * (629821992990513302721 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (62417580657542737563426965042502443204872577508941167755167017654460123023394755527756888186678438367183193343364065065352321 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P02AtanP5 * (q11EdgeS001G009082P02AtanDown ^ 2)) = N3.frac (62417580657542737563426965042502443204872577508941167755167017654460123023394755527756888186678438367183193343364065065352321) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62417580657542737563426965042502443204872577508941167755167017654460123023394755527756888186678438367183193343364065065352321 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (62417580657542737563426965042502443204872577508941167755167017654460123023394755527756888186678438367183193343364065065352321 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P02AtanP5 * (q11EdgeS001G009082P02AtanDown ^ 2)) = q11EdgeS001G009082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P02AtanDown ^ 2) 5 q11EdgeS001G009082P02AtanP5 q11EdgeS001G009082P02AtanP6 q11EdgeS001G009082P02AtanP5_exact hBridge19
def q11EdgeS001G009082P02AtanSeries : QI := ⟨((13666317911177493557279458816996640693481658254471752555062132512244726807986094588582318451554289033879921469885786583414411531327581774129746640784895913 : Rat) / (715 * 2 ^ 507)), ((13666317911449960796663382104959405997247298137418246833818192709829751041663331975535454714442142845065867503502737756383511333137498189204475158632288343 : Rat) / (715 * 2 ^ 507))⟩
def q11EdgeS001G009082P02AtanShifted : QI := ⟨((13666317911177493557279458816996640693481658254471752555062132512244726807986094588582318451554289033879921469885786583414411531327581774129746640784895913 : Rat) / (715 * 2 ^ 507)), ((13666317911449960796663382104959405997247298137418246833818192709829751041663331975535454714442142845065867503502737756383511333137498189204475158632288343 : Rat) / (715 * 2 ^ 507))⟩
def q11EdgeS001G009082P02AtanPositive : QI := ⟨((8714942140127541841832601992608711438570505238843498969779185715152097321080897558569615066178942729000453853472930509232091807350520390162758870545279173743432876725317 : Rat) / (13637542724609375 * 2 ^ 507)), ((8714942140132738742026423457722085000877551661577088211776149132164394582916850155558177213092902859453573711792504577593018350557053591448474857454054304699342665509819 : Rat) / (13637542724609375 * 2 ^ 507))⟩
def q11EdgeS001G009082P02AtanValue : QI := ⟨((1676951139019 : Rat) / 1099511627776), ((1676951139021 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4306eb211cfd2788 : q11EdgeS001G009082P02AtanSeries.lo = N3.frac (13666317911177493557279458816996640693481658254471752555062132512244726807986094588582318451554289033879921469885786583414411531327581774129746640784895913) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G009082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_65dd1d24f4d0a018 : q11EdgeS001G009082P02AtanSeries.hi = N3.frac (13666317911449960796663382104959405997247298137418246833818192709829751041663331975535454714442142845065867503502737756383511333137498189204475158632288343) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G009082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P02AtanSeries_exact : atser q11EdgeS001G009082P02AtanRatio = q11EdgeS001G009082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G009082P02AtanRatio q11EdgeS001G009082P02AtanDown q11EdgeS001G009082P02AtanUp q11EdgeS001G009082P02AtanH0 q11EdgeS001G009082P02AtanP6 q11EdgeS001G009082P02AtanSeries
    q11EdgeS001G009082P02AtanDown_exact q11EdgeS001G009082P02AtanUp_exact q11EdgeS001G009082P02AtanH0_exact q11EdgeS001G009082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P02AtanDown = N3.frac (25096254561) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G009082P02AtanUp = N3.frac (50192509123) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G009082P02AtanH0 = N3.frac (138598839595274670309077731414654390984372248084247530978606471115532788172485688130299453107965157405630697058698174779) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e9ad5d401e4d816a
  have hBridge7 : q11EdgeS001G009082P02AtanP6 = N3.frac (62417580657542737563426965042502443204872577508941167755167017654460123023394755527756888186678438367183193343364065065352321) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d39c81452476e58e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (25096254561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25096254561 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G009082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (25096254561 : Int) * (138598839595274670309077731414654390984372248084247530978606471115532788172485688130299453107965157405630697058698174779 : Int) * (((55 * 2 ^ 429 : Nat) : Int) : Int) = (3478311760342219338791963296718553241980229310706120611574841444157304493118790805447251212356576206970142308140963353519853917019 : Int) * 549755813888 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G009082P02AtanDown * q11EdgeS001G009082P02AtanH0) = N3.frac (3478311760342219338791963296718553241980229310706120611574841444157304493118790805447251212356576206970142308140963353519853917019) (((55 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (25096254561 : Int) * (62417580657542737563426965042502443204872577508941167755167017654460123023394755527756888186678438367183193343364065065352321 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1566447493263442306628579998238289499133926880732590799556276398127512384418491743116948767254095778312778608665945256979848948968186081 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G009082P02AtanDown * q11EdgeS001G009082P02AtanP6) = N3.frac (1566447493263442306628579998238289499133926880732590799556276398127512384418491743116948767254095778312778608665945256979848948968186081) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1566447493263442306628579998238289499133926880732590799556276398127512384418491743116948767254095778312778608665945256979848948968186081 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1566447493263442306628579998238289499133926880732590799556276398127512384418491743116948767254095778312778608665945256979848948968186081 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G009082P02AtanDown * q11EdgeS001G009082P02AtanP6) / (13 : Rat)) = N3.frac (1566447493263442306628579998238289499133926880732590799556276398127512384418491743116948767254095778312778608665945256979848948968186081) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((3478311760342219338791963296718553241980229310706120611574841444157304493118790805447251212356576206970142308140963353519853917019 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1566447493263442306628579998238289499133926880732590799556276398127512384418491743116948767254095778312778608665945256979848948968186081 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (13666317911177493557279458816996640693481658254471752555062132512244726807986094588582318451554289033879921469885786583414411531327581774129746640784895913 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G009082P02AtanDown * q11EdgeS001G009082P02AtanH0) - ((q11EdgeS001G009082P02AtanDown * q11EdgeS001G009082P02AtanP6) / (13 : Rat))) = N3.frac (13666317911177493557279458816996640693481658254471752555062132512244726807986094588582318451554289033879921469885786583414411531327581774129746640784895913) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((3478311760342219338791963296718553241980229310706120611574841444157304493118790805447251212356576206970142308140963353519853917019 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1566447493263442306628579998238289499133926880732590799556276398127512384418491743116948767254095778312778608665945256979848948968186081 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (13666317911177493729588683075975294422625458060683597459794089392829714759176498382608680737588380776744285867836322197820058484581560041913131027285364823 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G009082P02AtanDown * q11EdgeS001G009082P02AtanH0) + ((q11EdgeS001G009082P02AtanDown * q11EdgeS001G009082P02AtanP6) / (13 : Rat))) = N3.frac (13666317911177493729588683075975294422625458060683597459794089392829714759176498382608680737588380776744285867836322197820058484581560041913131027285364823) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((50192509123 : Int) * 549755813888 - (25096254561 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G009082P02AtanUp - q11EdgeS001G009082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((13666317911177493729588683075975294422625458060683597459794089392829714759176498382608680737588380776744285867836322197820058484581560041913131027285364823 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 507 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (13666317911449960796663382104959405997247298137418246833818192709829751041663331975535454714442142845065867503502737756383511333137498189204475158632288343 : Int) * ((715 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G009082P02AtanDown * q11EdgeS001G009082P02AtanH0) + ((q11EdgeS001G009082P02AtanDown * q11EdgeS001G009082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G009082P02AtanUp - q11EdgeS001G009082P02AtanDown)) = N3.frac (13666317911449960796663382104959405997247298137418246833818192709829751041663331975535454714442142845065867503502737756383511333137498189204475158632288343) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G009082P02AtanSeries.lo = N3.frac (13666317911177493557279458816996640693481658254471752555062132512244726807986094588582318451554289033879921469885786583414411531327581774129746640784895913) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4306eb211cfd2788
  have hBridge52 : q11EdgeS001G009082P02AtanSeries.hi = N3.frac (13666317911449960796663382104959405997247298137418246833818192709829751041663331975535454714442142845065867503502737756383511333137498189204475158632288343) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_65dd1d24f4d0a018
  have hInt53 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (13666317911177493557279458816996640693481658254471752555062132512244726807986094588582318451554289033879921469885786583414411531327581774129746640784895913 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (13666317911177493557279458816996640693481658254471752555062132512244726807986094588582318451554289033879921469885786583414411531327581774129746640784895913 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G009082P02AtanDown * q11EdgeS001G009082P02AtanH0) - ((q11EdgeS001G009082P02AtanDown * q11EdgeS001G009082P02AtanP6) / (13 : Rat))) = q11EdgeS001G009082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (13666317911449960796663382104959405997247298137418246833818192709829751041663331975535454714442142845065867503502737756383511333137498189204475158632288343 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (13666317911449960796663382104959405997247298137418246833818192709829751041663331975535454714442142845065867503502737756383511333137498189204475158632288343 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G009082P02AtanDown * q11EdgeS001G009082P02AtanH0) + ((q11EdgeS001G009082P02AtanDown * q11EdgeS001G009082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G009082P02AtanUp - q11EdgeS001G009082P02AtanDown)) = q11EdgeS001G009082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b86b574df5b7e611 : q11EdgeS001G009082P02AtanShifted.lo = N3.frac (13666317911177493557279458816996640693481658254471752555062132512244726807986094588582318451554289033879921469885786583414411531327581774129746640784895913) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G009082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4d723b181c1e0315 : q11EdgeS001G009082P02AtanShifted.hi = N3.frac (13666317911449960796663382104959405997247298137418246833818192709829751041663331975535454714442142845065867503502737756383511333137498189204475158632288343) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G009082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P02AtanShifted_exact : atanS q11EdgeS001G009082P02AtanReduced = q11EdgeS001G009082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G009082P02AtanReduced q11EdgeS001G009082P02AtanRatio q11EdgeS001G009082P02AtanIndex q11EdgeS001G009082P02AtanSeries q11EdgeS001G009082P02AtanShifted
    q11EdgeS001G009082P02AtanIndex_exact q11EdgeS001G009082P02AtanRatio_exact q11EdgeS001G009082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P02AtanSeries.lo = N3.frac (13666317911177493557279458816996640693481658254471752555062132512244726807986094588582318451554289033879921469885786583414411531327581774129746640784895913) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4306eb211cfd2788
  have hBridge5 : q11EdgeS001G009082P02AtanSeries.hi = N3.frac (13666317911449960796663382104959405997247298137418246833818192709829751041663331975535454714442142845065867503502737756383511333137498189204475158632288343) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_65dd1d24f4d0a018
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (13666317911177493557279458816996640693481658254471752555062132512244726807986094588582318451554289033879921469885786583414411531327581774129746640784895913 : Int) * 1) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (13666317911177493557279458816996640693481658254471752555062132512244726807986094588582318451554289033879921469885786583414411531327581774129746640784895913 : Int) * 1 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G009082P02AtanSeries.lo) = N3.frac (13666317911177493557279458816996640693481658254471752555062132512244726807986094588582318451554289033879921469885786583414411531327581774129746640784895913) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (13666317911449960796663382104959405997247298137418246833818192709829751041663331975535454714442142845065867503502737756383511333137498189204475158632288343 : Int) * 1) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (13666317911449960796663382104959405997247298137418246833818192709829751041663331975535454714442142845065867503502737756383511333137498189204475158632288343 : Int) * 1 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G009082P02AtanSeries.hi) = N3.frac (13666317911449960796663382104959405997247298137418246833818192709829751041663331975535454714442142845065867503502737756383511333137498189204475158632288343) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G009082P02AtanShifted.lo = N3.frac (13666317911177493557279458816996640693481658254471752555062132512244726807986094588582318451554289033879921469885786583414411531327581774129746640784895913) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b86b574df5b7e611
  have hBridge17 : q11EdgeS001G009082P02AtanShifted.hi = N3.frac (13666317911449960796663382104959405997247298137418246833818192709829751041663331975535454714442142845065867503502737756383511333137498189204475158632288343) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4d723b181c1e0315
  have hInt18 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (13666317911177493557279458816996640693481658254471752555062132512244726807986094588582318451554289033879921469885786583414411531327581774129746640784895913 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (13666317911177493557279458816996640693481658254471752555062132512244726807986094588582318451554289033879921469885786583414411531327581774129746640784895913 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G009082P02AtanSeries.lo) = q11EdgeS001G009082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (13666317911449960796663382104959405997247298137418246833818192709829751041663331975535454714442142845065867503502737756383511333137498189204475158632288343 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (13666317911449960796663382104959405997247298137418246833818192709829751041663331975535454714442142845065867503502737756383511333137498189204475158632288343 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G009082P02AtanSeries.hi) = q11EdgeS001G009082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G009082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c74c909767382617 : q11EdgeS001G009082P02AtanPositive.lo = N3.frac (8714942140127541841832601992608711438570505238843498969779185715152097321080897558569615066178942729000453853472930509232091807350520390162758870545279173743432876725317) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G009082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2077fe8dbc912a4b : q11EdgeS001G009082P02AtanPositive.hi = N3.frac (8714942140132738742026423457722085000877551661577088211776149132164394582916850155558177213092902859453573711792504577593018350557053591448474857454054304699342665509819) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G009082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P02AtanPositive_exact : atanP q11EdgeS001G009082P02AtanMagnitude = q11EdgeS001G009082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G009082P02AtanMagnitude q11EdgeS001G009082P02AtanReduced q11EdgeS001G009082P02AtanShifted q11EdgeS001G009082P02AtanPositive
    q11EdgeS001G009082P02AtanReduced_exact q11EdgeS001G009082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P02AtanMagnitude = N3.frac (9527309439972259418021) (434919971650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt7 : (1 : Int) * 434919971650000000000 < (9527309439972259418021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9092389468322259418020 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G009082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G009082P02AtanShifted.lo = N3.frac (13666317911177493557279458816996640693481658254471752555062132512244726807986094588582318451554289033879921469885786583414411531327581774129746640784895913) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b86b574df5b7e611
  have hBridge24 : q11EdgeS001G009082P02AtanShifted.hi = N3.frac (13666317911449960796663382104959405997247298137418246833818192709829751041663331975535454714442142845065867503502737756383511333137498189204475158632288343) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4d723b181c1e0315
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 507 : Nat) : Int) - (13666317911449960796663382104959405997247298137418246833818192709829751041663331975535454714442142845065867503502737756383511333137498189204475158632288343 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) = (8714942140127541841832601992608711438570505238843498969779185715152097321080897558569615066178942729000453853472930509232091807350520390162758870545279173743432876725317 : Int) * 100000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G009082P02AtanShifted.hi) = N3.frac (8714942140127541841832601992608711438570505238843498969779185715152097321080897558569615066178942729000453853472930509232091807350520390162758870545279173743432876725317) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 507 : Nat) : Int) - (13666317911177493557279458816996640693481658254471752555062132512244726807986094588582318451554289033879921469885786583414411531327581774129746640784895913 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) = (8714942140132738742026423457722085000877551661577088211776149132164394582916850155558177213092902859453573711792504577593018350557053591448474857454054304699342665509819 : Int) * 200000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G009082P02AtanShifted.lo) = N3.frac (8714942140132738742026423457722085000877551661577088211776149132164394582916850155558177213092902859453573711792504577593018350557053591448474857454054304699342665509819) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G009082P02AtanPositive.lo = N3.frac (8714942140127541841832601992608711438570505238843498969779185715152097321080897558569615066178942729000453853472930509232091807350520390162758870545279173743432876725317) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c74c909767382617
  have hBridge46 : q11EdgeS001G009082P02AtanPositive.hi = N3.frac (8714942140132738742026423457722085000877551661577088211776149132164394582916850155558177213092902859453573711792504577593018350557053591448474857454054304699342665509819) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2077fe8dbc912a4b
  have hInt47 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (8714942140127541841832601992608711438570505238843498969779185715152097321080897558569615066178942729000453853472930509232091807350520390162758870545279173743432876725317 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) = (8714942140127541841832601992608711438570505238843498969779185715152097321080897558569615066178942729000453853472930509232091807350520390162758870545279173743432876725317 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G009082P02AtanShifted.hi) = q11EdgeS001G009082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (8714942140132738742026423457722085000877551661577088211776149132164394582916850155558177213092902859453573711792504577593018350557053591448474857454054304699342665509819 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) = (8714942140132738742026423457722085000877551661577088211776149132164394582916850155558177213092902859453573711792504577593018350557053591448474857454054304699342665509819 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G009082P02AtanShifted.lo) = q11EdgeS001G009082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G009082P02AtanValue_exact : atanI q11EdgeS001G009082P02AtanArgument = q11EdgeS001G009082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G009082P02AtanArgument q11EdgeS001G009082P02AtanMagnitude q11EdgeS001G009082P02AtanPositive q11EdgeS001G009082P02AtanValue
    q11EdgeS001G009082P02AtanMagnitude_exact q11EdgeS001G009082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P02AtanArgument = N3.frac (9527309439972259418021) (434919971650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (434919971650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434919971649999999999 rfl
  have hInt7 : (0 : Int) * 434919971650000000000 ≤ (9527309439972259418021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9527309439972259418021 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G009082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G009082P02AtanPositive.lo = N3.frac (8714942140127541841832601992608711438570505238843498969779185715152097321080897558569615066178942729000453853472930509232091807350520390162758870545279173743432876725317) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c74c909767382617
  have hBridge10 : q11EdgeS001G009082P02AtanPositive.hi = N3.frac (8714942140132738742026423457722085000877551661577088211776149132164394582916850155558177213092902859453573711792504577593018350557053591448474857454054304699342665509819) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2077fe8dbc912a4b
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1676951139019 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) ≤ (8714942140127541841832601992608711438570505238843498969779185715152097321080897558569615066178942729000453853472930509232091807350520390162758870545279173743432876725317 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4950467921658224767554644013328369146137249755422566214674562379318235185020758436640059080422959297252039035126483787696470334703408598241894504536601678447639099604992 rfl
  have hInt13 : (8714942140127541841832601992608711438570505238843498969779185715152097321080897558569615066178942729000453853472930509232091807350520390162758870545279173743432876725317 : Int) * 1099511627776 < ((1676951139019 : Int)+1) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 763580624840167412766231556085042459904984284911396979858038519580045245714940554428149210624456406758908179598138894851357639979960679182739033613798321552360900395007 rfl
  have hBridge14 : (rdn q11EdgeS001G009082P02AtanPositive.lo) = N3.frac (1676951139019) 1099511627776 := root129_rdn_cert (1676951139019 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1676951139021 : Int)-1) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) < (8714942140132738742026423457722085000877551661577088211776149132164394582916850155558177213092902859453573711792504577593018350557053591448474857454054304699342665509819 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4950471566657881591968330322899327714701534774131830508456014450855876948753541252677408842250667471826471726922904901728757063465880144510911622066140431907781601132543 rfl
  have hInt17 : (8714942140132738742026423457722085000877551661577088211776149132164394582916850155558177213092902859453573711792504577593018350557053591448474857454054304699342665509819 : Int) * 1099511627776 ≤ (1676951139021 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 763576979840510588352545246514083891340699266202132686076586448042403481982157738390799448796748232184475487801717780819070911217489132913721916084259568092218398867456 rfl
  have hBridge18 : (rup q11EdgeS001G009082P02AtanPositive.hi) = N3.frac (1676951139021) 1099511627776 := root129_rup_cert (1676951139021 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G009082P02AtanValue.lo = N3.frac (1676951139019) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G009082P02AtanValue.hi = N3.frac (1676951139021) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1676951139019 : Int) * 1099511627776 = (1676951139019 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G009082P02AtanPositive.lo) = q11EdgeS001G009082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1676951139021 : Int) * 1099511627776 = (1676951139021 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G009082P02AtanPositive.hi) = q11EdgeS001G009082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G009082P02 : EV := ⟨⟨((-299219201743 : Rat) / 549755813888), ((-598438403483 : Rat) / 1099511627776)⟩, ⟨((1416882456359 : Rat) / 2199023255552), ((1416882456361 : Rat) / 2199023255552)⟩, ⟨((1676951139019 : Rat) / 1099511627776), ((1676951139021 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G009082P02AtU_exact : edge q11EdgeS001G009082P02U q11EdgeS001G009082Y = q11EdgeS001G009082P02 := by
  refine q11Edge082_exact q11EdgeS001G009082P02U q11EdgeS001G009082Y q11EdgeS001G009082P02LogArgument q11EdgeS001G009082P02AtanArgument q11EdgeS001G009082P02LogValue q11EdgeS001G009082P02AtanValue q11EdgeS001G009082P02
    q11EdgeS001G009082P02LogArgument_exact q11EdgeS001G009082P02AtanArgument_exact q11EdgeS001G009082P02LogValue_exact q11EdgeS001G009082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P02U = N3.frac (9527309439972259418021) (5007214026496063645000) := rfl
  have hBridge5 : q11EdgeS001G009082Y = N3.frac (86983994330000000) (1001442805299212729) := rfl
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
  have hInt17 : 0 < (5007214026496063645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5007214026496063644999 rfl
  have hInt18 : (0 : Int) * 5007214026496063645000 ≤ (9527309439972259418021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9527309439972259418021 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G009082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001442805299212729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001442805299212728 rfl
  have hInt22 : (0 : Int) * 1001442805299212729 ≤ (86983994330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86983994330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G009082P02LogValue.lo = N3.frac (1416882456359) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G009082P02LogValue.hi = N3.frac (1416882456361) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1416882456359 : Int) * (2199023255552 : Int) = (1416882456359 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P02LogValue.lo) = N3.frac (1416882456359) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1416882456361 : Int) * (2199023255552 : Int) = (1416882456361 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P02LogValue.hi) = N3.frac (1416882456361) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G009082P02AtanValue.lo = N3.frac (1676951139019) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G009082P02AtanValue.hi = N3.frac (1676951139021) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1416882456359 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-782140799193 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P02LogValue.lo) - (1 : Rat)) = N3.frac (-782140799193) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11010980089791012263940891607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9527309439972259418021 : Int) * (-782140799193 : Int) * (11010980089791012263940891607040000 : Int) = (-7451697419538916240960866006457053 : Int) * 5007214026496063645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P02LogValue.lo) - (1 : Rat))) = N3.frac (-7451697419538916240960866006457053) (11010980089791012263940891607040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8602328195149228331203821568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (86983994330000000 : Int) * (1676951139019 : Int) * (8602328195149228331203821568 : Int) = (1139593034125904201267734375 : Int) * 1001442805299212729 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G009082Y * q11EdgeS001G009082P02AtanValue.lo) = N3.frac (1139593034125904201267734375) (8602328195149228331203821568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11010980089791012263940891607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8602328195149228331203821568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11010980089791012263940891607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7451697419538916240960866006457053 : Int) * 8602328195149228331203821568 + (1139593034125904201267734375 : Int) * 11010980089791012263940891607040000) * (11010980089791012263940891607040000 : Int) = (-5993018335857758863338166006457053 : Int) * 11010980089791012263940891607040000 * 8602328195149228331203821568 := rfl
  have hBridge57 : ((q11EdgeS001G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P02AtanValue.lo)) = N3.frac (-5993018335857758863338166006457053) (11010980089791012263940891607040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1416882456361 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-782140799191 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P02LogValue.hi) - (1 : Rat)) = N3.frac (-782140799191) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11010980089791012263940891607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9527309439972259418021 : Int) * (-782140799191 : Int) * (11010980089791012263940891607040000 : Int) = (-7451697419519861622080921487621011 : Int) * 5007214026496063645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P02LogValue.hi) - (1 : Rat))) = N3.frac (-7451697419519861622080921487621011) (11010980089791012263940891607040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8602328195149228331203821568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (86983994330000000 : Int) * (1676951139021 : Int) * (8602328195149228331203821568 : Int) = (1139593034127263326179140625 : Int) * 1001442805299212729 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G009082Y * q11EdgeS001G009082P02AtanValue.hi) = N3.frac (1139593034127263326179140625) (8602328195149228331203821568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11010980089791012263940891607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8602328195149228331203821568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11010980089791012263940891607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7451697419519861622080921487621011 : Int) * 8602328195149228331203821568 + (1139593034127263326179140625 : Int) * 11010980089791012263940891607040000) * (11010980089791012263940891607040000 : Int) = (-5993018335836964564571621487621011 : Int) * 11010980089791012263940891607040000 * 8602328195149228331203821568 := rfl
  have hBridge77 : ((q11EdgeS001G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P02AtanValue.hi)) = N3.frac (-5993018335836964564571621487621011) (11010980089791012263940891607040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11010980089791012263940891607040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-598438403486 : Int) * 11010980089791012263940891607040000 ≤ (-5993018335857758863338166006457053 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 287189596395185082290807475535872 rfl
  have hInt80 : (-5993018335857758863338166006457053 : Int) * 1099511627776 < ((-598438403486 : Int)+1) * 11010980089791012263940891607040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10723790493395827181650084131504127 rfl
  have hBridge81 : (rdn ((q11EdgeS001G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P02AtanValue.lo))) = N3.frac (-598438403486) 1099511627776 := root129_rdn_cert (-598438403486 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11010980089791012263940891607040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-598438403483 : Int)-1) * 11010980089791012263940891607040000 < (-5993018335836964564571621487621011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1128802702076993470596256538558463 rfl
  have hInt84 : (-5993018335836964564571621487621011 : Int) * 1099511627776 ≤ (-598438403483 : Int) * 11010980089791012263940891607040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9882177387714018793344635068481536 rfl
  have hBridge85 : (rup ((q11EdgeS001G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P02AtanValue.hi))) = N3.frac (-598438403483) 1099511627776 := root129_rup_cert (-598438403483 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G009082P02.g.lo = N3.frac (-299219201743) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-598438403486 : Int) * 549755813888 = (-299219201743 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P02AtanValue.lo))) = q11EdgeS001G009082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G009082P02.g.hi = N3.frac (-598438403483) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-598438403483 : Int) * 1099511627776 = (-598438403483 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P02AtanValue.hi))) = q11EdgeS001G009082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G009082P02.l.lo = N3.frac (1416882456359) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1416882456359 : Int) * 2199023255552 = (1416882456359 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P02LogValue.lo) = q11EdgeS001G009082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G009082P02.l.hi = N3.frac (1416882456361) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1416882456361 : Int) * 2199023255552 = (1416882456361 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P02LogValue.hi) = q11EdgeS001G009082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G009082P02.a.lo = N3.frac (1676951139019) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1676951139019 : Int) * 1099511627776 = (1676951139019 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G009082P02AtanValue.lo = q11EdgeS001G009082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G009082P02.a.hi = N3.frac (1676951139021) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1676951139021 : Int) * 1099511627776 = (1676951139021 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G009082P02AtanValue.hi = q11EdgeS001G009082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G009082P02_exact : edge (q11EdgeS001G009082X - pinnedEdge 2) q11EdgeS001G009082Y = q11EdgeS001G009082P02 := by
  rw [q11EdgeS001G009082P02U_exact]
  exact q11EdgeS001G009082P02AtU_exact

end Li2Lean.P0.Q11Data
end
