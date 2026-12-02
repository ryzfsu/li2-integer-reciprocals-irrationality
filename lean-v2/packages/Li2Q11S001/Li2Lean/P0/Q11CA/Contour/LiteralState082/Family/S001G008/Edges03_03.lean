/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G008.Coordinates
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
def q11EdgeS001G008082P03U : Rat := ((556351972681281411231 : Rat) / 312932826778532751250)
def q11EdgeS001G008082P03LogArgument : Rat := ((310236825915510672974178018852902932935361 : Rat) / 97926954075603184570548309768894376562500)
def q11EdgeS001G008082P03AtanArgument : Rat := ((556351972681281411231 : Rat) / 26632844556250000000)
theorem q11EdgeS001G008082P03U_exact : q11EdgeS001G008082X - pinnedEdge 3 = q11EdgeS001G008082P03U := by
  have hBridge1 : q11EdgeS001G008082X = N3.frac (3007739957671457523049) (1251731307114131005000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312932826778532751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007739957671457523049 : Int) * 32 - (20 : Int) * 1251731307114131005000) * (312932826778532751250 : Int) = (556351972681281411231 : Int) * 1251731307114131005000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G008082X - pinnedEdge 3) = N3.frac (556351972681281411231) (312932826778532751250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G008082P03U = N3.frac (556351972681281411231) (312932826778532751250) := rfl
  have hInt9 : (312932826778532751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312932826778532751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (556351972681281411231 : Int) * 312932826778532751250 = (556351972681281411231 : Int) * 312932826778532751250 := rfl
  have hBridge12 : (q11EdgeS001G008082X - pinnedEdge 3) = q11EdgeS001G008082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G008082P03LogArgument_exact : q11EdgeS001G008082P03U ^ 2 + q11EdgeS001G008082Y ^ 2 = q11EdgeS001G008082P03LogArgument := by
  have hBridge1 : q11EdgeS001G008082P03U = N3.frac (556351972681281411231) (312932826778532751250) := rfl
  have hInt2 : (312932826778532751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312932826778532751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97926954075603184570548309768894376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (556351972681281411231 : Int) * (556351972681281411231 : Int) * (97926954075603184570548309768894376562500 : Int) = (309527517506353297714763956352902932935361 : Int) * 312932826778532751250 * 312932826778532751250 := rfl
  have hBridge6 : (q11EdgeS001G008082P03U * q11EdgeS001G008082P03U) = N3.frac (309527517506353297714763956352902932935361) (97926954075603184570548309768894376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P03U ^ 2) = (q11EdgeS001G008082P03U * q11EdgeS001G008082P03U) := pow_two q11EdgeS001G008082P03U
  have hBridge8 : (q11EdgeS001G008082P03U ^ 2) = N3.frac (309527517506353297714763956352902932935361) (97926954075603184570548309768894376562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082Y = N3.frac (21306275645000000) (250346261422826201) := rfl
  have hInt10 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62673250608386038125150918252092401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21306275645000000 : Int) * (21306275645000000 : Int) * (62673250608386038125150918252092401 : Int) = (453957381860720166025000000000000 : Int) * 250346261422826201 * 250346261422826201 := rfl
  have hBridge14 : (q11EdgeS001G008082Y * q11EdgeS001G008082Y) = N3.frac (453957381860720166025000000000000) (62673250608386038125150918252092401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G008082Y ^ 2) = (q11EdgeS001G008082Y * q11EdgeS001G008082Y) := pow_two q11EdgeS001G008082Y
  have hBridge16 : (q11EdgeS001G008082Y ^ 2) = N3.frac (453957381860720166025000000000000) (62673250608386038125150918252092401) := hBridge15.trans hBridge14
  have hInt17 : (97926954075603184570548309768894376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62673250608386038125150918252092401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97926954075603184570548309768894376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((309527517506353297714763956352902932935361 : Int) * 62673250608386038125150918252092401 + (453957381860720166025000000000000 : Int) * 97926954075603184570548309768894376562500) * (97926954075603184570548309768894376562500 : Int) = (310236825915510672974178018852902932935361 : Int) * 97926954075603184570548309768894376562500 * 62673250608386038125150918252092401 := rfl
  have hBridge21 : ((q11EdgeS001G008082P03U ^ 2) + (q11EdgeS001G008082Y ^ 2)) = N3.frac (310236825915510672974178018852902932935361) (97926954075603184570548309768894376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G008082P03LogArgument = N3.frac (310236825915510672974178018852902932935361) (97926954075603184570548309768894376562500) := rfl
  have hInt23 : (97926954075603184570548309768894376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97926954075603184570548309768894376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (310236825915510672974178018852902932935361 : Int) * 97926954075603184570548309768894376562500 = (310236825915510672974178018852902932935361 : Int) * 97926954075603184570548309768894376562500 := rfl
  have hBridge26 : ((q11EdgeS001G008082P03U ^ 2) + (q11EdgeS001G008082Y ^ 2)) = q11EdgeS001G008082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G008082P03AtanArgument_exact : q11EdgeS001G008082P03U / q11EdgeS001G008082Y = q11EdgeS001G008082P03AtanArgument := by
  have hBridge1 : q11EdgeS001G008082P03U = N3.frac (556351972681281411231) (312932826778532751250) := rfl
  have hBridge2 : q11EdgeS001G008082Y = N3.frac (21306275645000000) (250346261422826201) := rfl
  have hInt3 : (312932826778532751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26632844556250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21306275645000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (556351972681281411231 : Int) * 250346261422826201 * (26632844556250000000 : Int) = (556351972681281411231 : Int) * 312932826778532751250 * (21306275645000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G008082P03U / q11EdgeS001G008082Y) = N3.frac (556351972681281411231) (26632844556250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G008082P03AtanArgument = N3.frac (556351972681281411231) (26632844556250000000) := rfl
  have hInt10 : (26632844556250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (26632844556250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (556351972681281411231 : Int) * 26632844556250000000 = (556351972681281411231 : Int) * 26632844556250000000 := rfl
  have hBridge13 : (q11EdgeS001G008082P03U / q11EdgeS001G008082Y) = q11EdgeS001G008082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G008082P03LogK : Int := 2
def q11EdgeS001G008082P03LogDown : Rat := ((870825097845 : Rat) / 1099511627776)
def q11EdgeS001G008082P03LogUp : Rat := ((435412548923 : Rat) / 549755813888)
def q11EdgeS001G008082P03LogY : Rat := ((-228686529931 : Rat) / 1970336725621)
theorem q11EdgeS001G008082P03LogK_exact : logRed q11EdgeS001G008082P03LogArgument = q11EdgeS001G008082P03LogK := by
  have hBridge1 : q11EdgeS001G008082P03LogArgument = N3.frac (310236825915510672974178018852902932935361) (97926954075603184570548309768894376562500) := rfl
  have hInt2 : (97926954075603184570548309768894376562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-13601185528719633900704128032232146576759 : Int) * 310236825915510672974178018852902932935361 + (43089144015040838962534336019384490733006 : Int) * 97926954075603184570548309768894376562500 = 1 := rfl
  have hBridge4 : q11EdgeS001G008082P03LogArgument.num = (310236825915510672974178018852902932935361 : Int) ∧ q11EdgeS001G008082P03LogArgument.den = (97926954075603184570548309768894376562500 : Nat) := N3.canonical hInt2 (-13601185528719633900704128032232146576759) (43089144015040838962534336019384490733006) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 310236825915510672974178018852902932935361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (310236825915510672974178018852902932935361 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 310236825915510672974178018852902932935361 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97926954075603184570548309768894376562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97926954075603184570548309768894376562500 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97926954075603184570548309768894376562500 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (97926954075603184570548309768894376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (195853908151206369141096619537788753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (310236825915510672974178018852902932935361 : Int) * 1 * (195853908151206369141096619537788753125000 : Int) = (310236825915510672974178018852902932935361 : Int) * 97926954075603184570548309768894376562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G008082P03LogArgument / pow2z (1 : Int)) = N3.frac (310236825915510672974178018852902932935361) (195853908151206369141096619537788753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (195853908151206369141096619537788753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195853908151206369141096619537788753124999 rfl
  have hInt41 : (4 : Int) * 195853908151206369141096619537788753125000 < (310236825915510672974178018852902932935361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147294845141706542358147578407553786306082 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G008082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G008082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G008082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 310236825915510672974178018852902932935361 : Int) - (Nat.log2 97926954075603184570548309768894376562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G008082P03LogArgument (1) he hBridge42
theorem q11EdgeS001G008082P03LogDown_exact : rdn (q11EdgeS001G008082P03LogArgument / pow2z q11EdgeS001G008082P03LogK) = q11EdgeS001G008082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G008082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G008082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G008082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P03LogArgument = N3.frac (310236825915510672974178018852902932935361) (97926954075603184570548309768894376562500) := rfl
  have hInt10 : (97926954075603184570548309768894376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (391707816302412738282193239075577506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (310236825915510672974178018852902932935361 : Int) * 1 * (391707816302412738282193239075577506250000 : Int) = (310236825915510672974178018852902932935361 : Int) * 97926954075603184570548309768894376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P03LogArgument / pow2z q11EdgeS001G008082P03LogK) = N3.frac (310236825915510672974178018852902932935361) (391707816302412738282193239075577506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (391707816302412738282193239075577506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (870825097845 : Int) * 391707816302412738282193239075577506250000 ≤ (310236825915510672974178018852902932935361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 222822563974380085366860864645985868937136 rfl
  have hInt18 : (310236825915510672974178018852902932935361 : Int) * 1099511627776 < ((870825097845 : Int)+1) * 391707816302412738282193239075577506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168885252328032652915332374429591637312863 rfl
  have hBridge19 : (rdn (q11EdgeS001G008082P03LogArgument / pow2z q11EdgeS001G008082P03LogK)) = N3.frac (870825097845) 1099511627776 := root129_rdn_cert (870825097845 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G008082P03LogDown = N3.frac (870825097845) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (870825097845 : Int) * 1099511627776 = (870825097845 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G008082P03LogArgument / pow2z q11EdgeS001G008082P03LogK)) = q11EdgeS001G008082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G008082P03LogUp_exact : rup (q11EdgeS001G008082P03LogArgument / pow2z q11EdgeS001G008082P03LogK) = q11EdgeS001G008082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G008082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G008082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G008082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P03LogArgument = N3.frac (310236825915510672974178018852902932935361) (97926954075603184570548309768894376562500) := rfl
  have hInt10 : (97926954075603184570548309768894376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (391707816302412738282193239075577506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (310236825915510672974178018852902932935361 : Int) * 1 * (391707816302412738282193239075577506250000 : Int) = (310236825915510672974178018852902932935361 : Int) * 97926954075603184570548309768894376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P03LogArgument / pow2z q11EdgeS001G008082P03LogK) = N3.frac (310236825915510672974178018852902932935361) (391707816302412738282193239075577506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (391707816302412738282193239075577506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((870825097846 : Int)-1) * 391707816302412738282193239075577506250000 < (310236825915510672974178018852902932935361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 222822563974380085366860864645985868937135 rfl
  have hInt18 : (310236825915510672974178018852902932935361 : Int) * 1099511627776 ≤ (870825097846 : Int) * 391707816302412738282193239075577506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168885252328032652915332374429591637312864 rfl
  have hBridge19 : (rup (q11EdgeS001G008082P03LogArgument / pow2z q11EdgeS001G008082P03LogK)) = N3.frac (870825097846) 1099511627776 := root129_rup_cert (870825097846 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G008082P03LogUp = N3.frac (435412548923) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (870825097846 : Int) * 549755813888 = (435412548923 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G008082P03LogArgument / pow2z q11EdgeS001G008082P03LogK)) = q11EdgeS001G008082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G008082P03LogY_exact : logCoordinate q11EdgeS001G008082P03LogDown = q11EdgeS001G008082P03LogY := by
  have hBridge1 : q11EdgeS001G008082P03LogDown = N3.frac (870825097845) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((870825097845 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-228686529931 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G008082P03LogDown - (1 : Rat)) = N3.frac (-228686529931) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((870825097845 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1970336725621 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G008082P03LogDown + (1 : Rat)) = N3.frac (1970336725621) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1970336725621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1970336725621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-228686529931 : Int) * 1099511627776 * (1970336725621 : Int) = (-228686529931 : Int) * 1099511627776 * (1970336725621 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G008082P03LogDown - (1 : Rat)) / (q11EdgeS001G008082P03LogDown + (1 : Rat))) = N3.frac (-228686529931) (1970336725621) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G008082P03LogDown = ((q11EdgeS001G008082P03LogDown - (1 : Rat)) / (q11EdgeS001G008082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G008082P03LogDown = N3.frac (-228686529931) (1970336725621) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G008082P03LogY = N3.frac (-228686529931) (1970336725621) := rfl
  have hInt23 : (1970336725621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1970336725621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-228686529931 : Int) * 1970336725621 = (-228686529931 : Int) * 1970336725621 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G008082P03LogDown = q11EdgeS001G008082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G008082P03LogH0 : Rat := ((3069512243255592550609816624385662472675957949027038558948335302421668883311025876045997312504805020381436317799706410436364428 : Rat) / 3055679231275395070051688429733470896024674707468887718714608597389116161752179527217690832832536693936169893199029092042706465)
def q11EdgeS001G008082P03LogH1 : Rat := ((264506034073518448711400881783419691163809607946712728196912660362504145892409449003121158029842234883 : Rat) / 787094463819018679510388547242409716217144557558808417362625700159960907764478714227994758034949797865)
def q11EdgeS001G008082P03LogH2 : Rat := ((40942905766416771390732442698370201548281013394227404533073817403037890596448 : Rat) / 202743039463592856284207262053422100992756863462757368457506572221323459233265)
def q11EdgeS001G008082P03LogH3 : Rat := ((1507902501130387819134090424315800856448449361699519 : Rat) / 10444677720509905181635410448717001952003159607450533)
def q11EdgeS001G008082P03LogH4 : Rat := ((43175172696386661645974900 : Rat) / 384340454420757499945728459)
def q11EdgeS001G008082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G008082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G008082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G008082P03LogP1 : Rat := ((52297528971882158864761 : Rat) / 3882226812330883837835641)
def q11EdgeS001G008082P03LogP2 : Rat := ((2735031536564853776415503941244538416287587121 : Rat) / 15071685022380815557915455192953826770567329880881)
def q11EdgeS001G008082P03LogP3 : Rat := ((143035391022511818507850158769855594293970548982987693177757244343081 : Rat) / 58511699700892599216221432050049668396178026973378749915586312329386279721)
def q11EdgeS001G008082P03LogP4 : Rat := ((7480397506004305079769252426003063429102456495388847518898218905353128976145387024165068641 : Rat) / 227155689413858204764902899637059081159349078660550769801623578689743407724236281162480449649336161)
def q11EdgeS001G008082P03LogP5 : Rat := ((391206305291455190331812718194255192686192830686190679861009689561536553898514130167695783205825535437216201059801 : Rat) / 881869908015987033203950484771564472157193277768798764419800461006959931241610253165278739634209724079702710879950675914201)
def q11EdgeS001G008082P03LogP6 : Rat := ((20459123084962854525289550030647132835658862645155536067298607547941941307793871834535852624394648090167459250058623320711802175232572561 : Rat) / 3423619001887435084584804334993722249368090929705440786239677055291259787286734037683150168990035321363321870400102602106580312796879172440855837841)
theorem q11EdgeS001G008082P03LogH6_exact : hsum (q11EdgeS001G008082P03LogY ^ 2) 6 0 = q11EdgeS001G008082P03LogH6 := by
  have hBridge1 : q11EdgeS001G008082P03LogY = N3.frac (-228686529931) (1970336725621) := rfl
  have hInt2 : (1970336725621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970336725621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3882226812330883837835641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228686529931 : Int) * (-228686529931 : Int) * (3882226812330883837835641 : Int) = (52297528971882158864761 : Int) * 1970336725621 * 1970336725621 := rfl
  have hBridge6 : (q11EdgeS001G008082P03LogY * q11EdgeS001G008082P03LogY) = N3.frac (52297528971882158864761) (3882226812330883837835641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P03LogY ^ 2) = (q11EdgeS001G008082P03LogY * q11EdgeS001G008082P03LogY) := pow_two q11EdgeS001G008082P03LogY
  have hBridge8 : (q11EdgeS001G008082P03LogY ^ 2) = N3.frac (52297528971882158864761) (3882226812330883837835641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G008082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G008082P03LogH5_exact : hsum (q11EdgeS001G008082P03LogY ^ 2) 5 1 = q11EdgeS001G008082P03LogH5 := by
  have hBridge1 : q11EdgeS001G008082P03LogY = N3.frac (-228686529931) (1970336725621) := rfl
  have hInt2 : (1970336725621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970336725621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3882226812330883837835641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228686529931 : Int) * (-228686529931 : Int) * (3882226812330883837835641 : Int) = (52297528971882158864761 : Int) * 1970336725621 * 1970336725621 := rfl
  have hBridge6 : (q11EdgeS001G008082P03LogY * q11EdgeS001G008082P03LogY) = N3.frac (52297528971882158864761) (3882226812330883837835641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P03LogY ^ 2) = (q11EdgeS001G008082P03LogY * q11EdgeS001G008082P03LogY) := pow_two q11EdgeS001G008082P03LogY
  have hBridge8 : (q11EdgeS001G008082P03LogY ^ 2) = N3.frac (52297528971882158864761) (3882226812330883837835641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3882226812330883837835641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52297528971882158864761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3882226812330883837835641 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G008082P03LogY ^ 2) * q11EdgeS001G008082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G008082P03LogY ^ 2) * q11EdgeS001G008082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G008082P03LogY ^ 2) * q11EdgeS001G008082P03LogH6)) = q11EdgeS001G008082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P03LogY ^ 2) 5 0 q11EdgeS001G008082P03LogH6 q11EdgeS001G008082P03LogH5 q11EdgeS001G008082P03LogH6_exact hBridge32
theorem q11EdgeS001G008082P03LogH4_exact : hsum (q11EdgeS001G008082P03LogY ^ 2) 4 2 = q11EdgeS001G008082P03LogH4 := by
  have hBridge1 : q11EdgeS001G008082P03LogY = N3.frac (-228686529931) (1970336725621) := rfl
  have hInt2 : (1970336725621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970336725621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3882226812330883837835641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228686529931 : Int) * (-228686529931 : Int) * (3882226812330883837835641 : Int) = (52297528971882158864761 : Int) * 1970336725621 * 1970336725621 := rfl
  have hBridge6 : (q11EdgeS001G008082P03LogY * q11EdgeS001G008082P03LogY) = N3.frac (52297528971882158864761) (3882226812330883837835641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P03LogY ^ 2) = (q11EdgeS001G008082P03LogY * q11EdgeS001G008082P03LogY) := pow_two q11EdgeS001G008082P03LogY
  have hBridge8 : (q11EdgeS001G008082P03LogY ^ 2) = N3.frac (52297528971882158864761) (3882226812330883837835641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P03LogH4 = N3.frac (43175172696386661645974900) (384340454420757499945728459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3882226812330883837835641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42704494935639722216192051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52297528971882158864761 : Int) * (1 : Int) * (42704494935639722216192051 : Int) = (52297528971882158864761 : Int) * 3882226812330883837835641 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G008082P03LogY ^ 2) * q11EdgeS001G008082P03LogH5) = N3.frac (52297528971882158864761) (42704494935639722216192051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42704494935639722216192051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (384340454420757499945728459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42704494935639722216192051 + (52297528971882158864761 : Int) * 9) * (384340454420757499945728459 : Int) = (43175172696386661645974900 : Int) * 9 * 42704494935639722216192051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G008082P03LogY ^ 2) * q11EdgeS001G008082P03LogH5)) = N3.frac (43175172696386661645974900) (384340454420757499945728459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (384340454420757499945728459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (384340454420757499945728459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43175172696386661645974900 : Int) * 384340454420757499945728459 = (43175172696386661645974900 : Int) * 384340454420757499945728459 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G008082P03LogY ^ 2) * q11EdgeS001G008082P03LogH5)) = q11EdgeS001G008082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P03LogY ^ 2) 4 1 q11EdgeS001G008082P03LogH5 q11EdgeS001G008082P03LogH4 q11EdgeS001G008082P03LogH5_exact hBridge32
theorem q11EdgeS001G008082P03LogH3_exact : hsum (q11EdgeS001G008082P03LogY ^ 2) 3 3 = q11EdgeS001G008082P03LogH3 := by
  have hBridge1 : q11EdgeS001G008082P03LogY = N3.frac (-228686529931) (1970336725621) := rfl
  have hInt2 : (1970336725621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970336725621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3882226812330883837835641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228686529931 : Int) * (-228686529931 : Int) * (3882226812330883837835641 : Int) = (52297528971882158864761 : Int) * 1970336725621 * 1970336725621 := rfl
  have hBridge6 : (q11EdgeS001G008082P03LogY * q11EdgeS001G008082P03LogY) = N3.frac (52297528971882158864761) (3882226812330883837835641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P03LogY ^ 2) = (q11EdgeS001G008082P03LogY * q11EdgeS001G008082P03LogY) := pow_two q11EdgeS001G008082P03LogY
  have hBridge8 : (q11EdgeS001G008082P03LogY ^ 2) = N3.frac (52297528971882158864761) (3882226812330883837835641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P03LogH3 = N3.frac (1507902501130387819134090424315800856448449361699519) (10444677720509905181635410448717001952003159607450533) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P03LogH4 = N3.frac (43175172696386661645974900) (384340454420757499945728459) := rfl
  have hInt19 : (3882226812330883837835641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (384340454420757499945728459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1492096817215700740233630064102428850286165658207219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52297528971882158864761 : Int) * (43175172696386661645974900 : Int) * (1492096817215700740233630064102428850286165658207219 : Int) = (2257954844955296985780051459053143737469100498900 : Int) * 3882226812330883837835641 * 384340454420757499945728459 := rfl
  have hBridge23 : ((q11EdgeS001G008082P03LogY ^ 2) * q11EdgeS001G008082P03LogH4) = N3.frac (2257954844955296985780051459053143737469100498900) (1492096817215700740233630064102428850286165658207219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1492096817215700740233630064102428850286165658207219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10444677720509905181635410448717001952003159607450533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1492096817215700740233630064102428850286165658207219 + (2257954844955296985780051459053143737469100498900 : Int) * 7) * (10444677720509905181635410448717001952003159607450533 : Int) = (1507902501130387819134090424315800856448449361699519 : Int) * 7 * 1492096817215700740233630064102428850286165658207219 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G008082P03LogY ^ 2) * q11EdgeS001G008082P03LogH4)) = N3.frac (1507902501130387819134090424315800856448449361699519) (10444677720509905181635410448717001952003159607450533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10444677720509905181635410448717001952003159607450533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10444677720509905181635410448717001952003159607450533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1507902501130387819134090424315800856448449361699519 : Int) * 10444677720509905181635410448717001952003159607450533 = (1507902501130387819134090424315800856448449361699519 : Int) * 10444677720509905181635410448717001952003159607450533 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G008082P03LogY ^ 2) * q11EdgeS001G008082P03LogH4)) = q11EdgeS001G008082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P03LogY ^ 2) 3 2 q11EdgeS001G008082P03LogH4 q11EdgeS001G008082P03LogH3 q11EdgeS001G008082P03LogH4_exact hBridge32
theorem q11EdgeS001G008082P03LogH2_exact : hsum (q11EdgeS001G008082P03LogY ^ 2) 2 4 = q11EdgeS001G008082P03LogH2 := by
  have hBridge1 : q11EdgeS001G008082P03LogY = N3.frac (-228686529931) (1970336725621) := rfl
  have hInt2 : (1970336725621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970336725621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3882226812330883837835641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228686529931 : Int) * (-228686529931 : Int) * (3882226812330883837835641 : Int) = (52297528971882158864761 : Int) * 1970336725621 * 1970336725621 := rfl
  have hBridge6 : (q11EdgeS001G008082P03LogY * q11EdgeS001G008082P03LogY) = N3.frac (52297528971882158864761) (3882226812330883837835641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P03LogY ^ 2) = (q11EdgeS001G008082P03LogY * q11EdgeS001G008082P03LogY) := pow_two q11EdgeS001G008082P03LogY
  have hBridge8 : (q11EdgeS001G008082P03LogY ^ 2) = N3.frac (52297528971882158864761) (3882226812330883837835641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P03LogH2 = N3.frac (40942905766416771390732442698370201548281013394227404533073817403037890596448) (202743039463592856284207262053422100992756863462757368457506572221323459233265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P03LogH3 = N3.frac (1507902501130387819134090424315800856448449361699519) (10444677720509905181635410448717001952003159607450533) := rfl
  have hInt19 : (3882226812330883837835641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10444677720509905181635410448717001952003159607450533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40548607892718571256841452410684420198551372692551473691501314444264691846653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52297528971882158864761 : Int) * (1507902501130387819134090424315800856448449361699519 : Int) * (40548607892718571256841452410684420198551372692551473691501314444264691846653 : Int) = (78859574739640026778198057537156269945928140335186168314500591754639749959 : Int) * 3882226812330883837835641 * 10444677720509905181635410448717001952003159607450533 := rfl
  have hBridge23 : ((q11EdgeS001G008082P03LogY ^ 2) * q11EdgeS001G008082P03LogH3) = N3.frac (78859574739640026778198057537156269945928140335186168314500591754639749959) (40548607892718571256841452410684420198551372692551473691501314444264691846653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40548607892718571256841452410684420198551372692551473691501314444264691846653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (202743039463592856284207262053422100992756863462757368457506572221323459233265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40548607892718571256841452410684420198551372692551473691501314444264691846653 + (78859574739640026778198057537156269945928140335186168314500591754639749959 : Int) * 5) * (202743039463592856284207262053422100992756863462757368457506572221323459233265 : Int) = (40942905766416771390732442698370201548281013394227404533073817403037890596448 : Int) * 5 * 40548607892718571256841452410684420198551372692551473691501314444264691846653 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G008082P03LogY ^ 2) * q11EdgeS001G008082P03LogH3)) = N3.frac (40942905766416771390732442698370201548281013394227404533073817403037890596448) (202743039463592856284207262053422100992756863462757368457506572221323459233265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (202743039463592856284207262053422100992756863462757368457506572221323459233265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (202743039463592856284207262053422100992756863462757368457506572221323459233265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40942905766416771390732442698370201548281013394227404533073817403037890596448 : Int) * 202743039463592856284207262053422100992756863462757368457506572221323459233265 = (40942905766416771390732442698370201548281013394227404533073817403037890596448 : Int) * 202743039463592856284207262053422100992756863462757368457506572221323459233265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G008082P03LogY ^ 2) * q11EdgeS001G008082P03LogH3)) = q11EdgeS001G008082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P03LogY ^ 2) 2 3 q11EdgeS001G008082P03LogH3 q11EdgeS001G008082P03LogH2 q11EdgeS001G008082P03LogH3_exact hBridge32
theorem q11EdgeS001G008082P03LogH1_exact : hsum (q11EdgeS001G008082P03LogY ^ 2) 1 5 = q11EdgeS001G008082P03LogH1 := by
  have hBridge1 : q11EdgeS001G008082P03LogY = N3.frac (-228686529931) (1970336725621) := rfl
  have hInt2 : (1970336725621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970336725621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3882226812330883837835641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228686529931 : Int) * (-228686529931 : Int) * (3882226812330883837835641 : Int) = (52297528971882158864761 : Int) * 1970336725621 * 1970336725621 := rfl
  have hBridge6 : (q11EdgeS001G008082P03LogY * q11EdgeS001G008082P03LogY) = N3.frac (52297528971882158864761) (3882226812330883837835641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P03LogY ^ 2) = (q11EdgeS001G008082P03LogY * q11EdgeS001G008082P03LogY) := pow_two q11EdgeS001G008082P03LogY
  have hBridge8 : (q11EdgeS001G008082P03LogY ^ 2) = N3.frac (52297528971882158864761) (3882226812330883837835641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P03LogH1 = N3.frac (264506034073518448711400881783419691163809607946712728196912660362504145892409449003121158029842234883) (787094463819018679510388547242409716217144557558808417362625700159960907764478714227994758034949797865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P03LogH2 = N3.frac (40942905766416771390732442698370201548281013394227404533073817403037890596448) (202743039463592856284207262053422100992756863462757368457506572221323459233265) := rfl
  have hInt19 : (3882226812330883837835641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (202743039463592856284207262053422100992756863462757368457506572221323459233265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (787094463819018679510388547242409716217144557558808417362625700159960907764478714227994758034949797865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52297528971882158864761 : Int) * (40942905766416771390732442698370201548281013394227404533073817403037890596448 : Int) * (787094463819018679510388547242409716217144557558808417362625700159960907764478714227994758034949797865 : Int) = (2141212800512222207938032702616452424761422093776589076037426975850509970916544260456238684858968928 : Int) * 3882226812330883837835641 * 202743039463592856284207262053422100992756863462757368457506572221323459233265 := rfl
  have hBridge23 : ((q11EdgeS001G008082P03LogY ^ 2) * q11EdgeS001G008082P03LogH2) = N3.frac (2141212800512222207938032702616452424761422093776589076037426975850509970916544260456238684858968928) (787094463819018679510388547242409716217144557558808417362625700159960907764478714227994758034949797865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (787094463819018679510388547242409716217144557558808417362625700159960907764478714227994758034949797865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (787094463819018679510388547242409716217144557558808417362625700159960907764478714227994758034949797865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 787094463819018679510388547242409716217144557558808417362625700159960907764478714227994758034949797865 + (2141212800512222207938032702616452424761422093776589076037426975850509970916544260456238684858968928 : Int) * 3) * (787094463819018679510388547242409716217144557558808417362625700159960907764478714227994758034949797865 : Int) = (264506034073518448711400881783419691163809607946712728196912660362504145892409449003121158029842234883 : Int) * 3 * 787094463819018679510388547242409716217144557558808417362625700159960907764478714227994758034949797865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G008082P03LogY ^ 2) * q11EdgeS001G008082P03LogH2)) = N3.frac (264506034073518448711400881783419691163809607946712728196912660362504145892409449003121158029842234883) (787094463819018679510388547242409716217144557558808417362625700159960907764478714227994758034949797865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (787094463819018679510388547242409716217144557558808417362625700159960907764478714227994758034949797865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (787094463819018679510388547242409716217144557558808417362625700159960907764478714227994758034949797865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (264506034073518448711400881783419691163809607946712728196912660362504145892409449003121158029842234883 : Int) * 787094463819018679510388547242409716217144557558808417362625700159960907764478714227994758034949797865 = (264506034073518448711400881783419691163809607946712728196912660362504145892409449003121158029842234883 : Int) * 787094463819018679510388547242409716217144557558808417362625700159960907764478714227994758034949797865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G008082P03LogY ^ 2) * q11EdgeS001G008082P03LogH2)) = q11EdgeS001G008082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P03LogY ^ 2) 1 4 q11EdgeS001G008082P03LogH2 q11EdgeS001G008082P03LogH1 q11EdgeS001G008082P03LogH2_exact hBridge32
theorem q11EdgeS001G008082P03LogH0_exact : hsum (q11EdgeS001G008082P03LogY ^ 2) 0 6 = q11EdgeS001G008082P03LogH0 := by
  have hBridge1 : q11EdgeS001G008082P03LogY = N3.frac (-228686529931) (1970336725621) := rfl
  have hInt2 : (1970336725621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970336725621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3882226812330883837835641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228686529931 : Int) * (-228686529931 : Int) * (3882226812330883837835641 : Int) = (52297528971882158864761 : Int) * 1970336725621 * 1970336725621 := rfl
  have hBridge6 : (q11EdgeS001G008082P03LogY * q11EdgeS001G008082P03LogY) = N3.frac (52297528971882158864761) (3882226812330883837835641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P03LogY ^ 2) = (q11EdgeS001G008082P03LogY * q11EdgeS001G008082P03LogY) := pow_two q11EdgeS001G008082P03LogY
  have hBridge8 : (q11EdgeS001G008082P03LogY ^ 2) = N3.frac (52297528971882158864761) (3882226812330883837835641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P03LogH0 = N3.frac (3069512243255592550609816624385662472675957949027038558948335302421668883311025876045997312504805020381436317799706410436364428) (3055679231275395070051688429733470896024674707468887718714608597389116161752179527217690832832536693936169893199029092042706465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P03LogH1 = N3.frac (264506034073518448711400881783419691163809607946712728196912660362504145892409449003121158029842234883) (787094463819018679510388547242409716217144557558808417362625700159960907764478714227994758034949797865) := rfl
  have hInt19 : (3882226812330883837835641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (787094463819018679510388547242409716217144557558808417362625700159960907764478714227994758034949797865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3055679231275395070051688429733470896024674707468887718714608597389116161752179527217690832832536693936169893199029092042706465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52297528971882158864761 : Int) * (264506034073518448711400881783419691163809607946712728196912660362504145892409449003121158029842234883 : Int) * (3055679231275395070051688429733470896024674707468887718714608597389116161752179527217690832832536693936169893199029092042706465 : Int) = (13833011980197480558128194652191576651283241558150840233726705032552721558846348828306479672268326445266424600677318393657963 : Int) * 3882226812330883837835641 * 787094463819018679510388547242409716217144557558808417362625700159960907764478714227994758034949797865 := rfl
  have hBridge23 : ((q11EdgeS001G008082P03LogY ^ 2) * q11EdgeS001G008082P03LogH1) = N3.frac (13833011980197480558128194652191576651283241558150840233726705032552721558846348828306479672268326445266424600677318393657963) (3055679231275395070051688429733470896024674707468887718714608597389116161752179527217690832832536693936169893199029092042706465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3055679231275395070051688429733470896024674707468887718714608597389116161752179527217690832832536693936169893199029092042706465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3055679231275395070051688429733470896024674707468887718714608597389116161752179527217690832832536693936169893199029092042706465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3055679231275395070051688429733470896024674707468887718714608597389116161752179527217690832832536693936169893199029092042706465 + (13833011980197480558128194652191576651283241558150840233726705032552721558846348828306479672268326445266424600677318393657963 : Int) * 1) * (3055679231275395070051688429733470896024674707468887718714608597389116161752179527217690832832536693936169893199029092042706465 : Int) = (3069512243255592550609816624385662472675957949027038558948335302421668883311025876045997312504805020381436317799706410436364428 : Int) * 1 * 3055679231275395070051688429733470896024674707468887718714608597389116161752179527217690832832536693936169893199029092042706465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G008082P03LogY ^ 2) * q11EdgeS001G008082P03LogH1)) = N3.frac (3069512243255592550609816624385662472675957949027038558948335302421668883311025876045997312504805020381436317799706410436364428) (3055679231275395070051688429733470896024674707468887718714608597389116161752179527217690832832536693936169893199029092042706465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3055679231275395070051688429733470896024674707468887718714608597389116161752179527217690832832536693936169893199029092042706465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3055679231275395070051688429733470896024674707468887718714608597389116161752179527217690832832536693936169893199029092042706465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3069512243255592550609816624385662472675957949027038558948335302421668883311025876045997312504805020381436317799706410436364428 : Int) * 3055679231275395070051688429733470896024674707468887718714608597389116161752179527217690832832536693936169893199029092042706465 = (3069512243255592550609816624385662472675957949027038558948335302421668883311025876045997312504805020381436317799706410436364428 : Int) * 3055679231275395070051688429733470896024674707468887718714608597389116161752179527217690832832536693936169893199029092042706465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G008082P03LogY ^ 2) * q11EdgeS001G008082P03LogH1)) = q11EdgeS001G008082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P03LogY ^ 2) 0 5 q11EdgeS001G008082P03LogH1 q11EdgeS001G008082P03LogH0 q11EdgeS001G008082P03LogH1_exact hBridge32
theorem q11EdgeS001G008082P03LogP0_exact : (q11EdgeS001G008082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G008082P03LogP0 := by
  have hBridge1 : q11EdgeS001G008082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G008082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G008082P03LogP1_exact : (q11EdgeS001G008082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G008082P03LogP1 := by
  have hBridge1 : q11EdgeS001G008082P03LogP1 = N3.frac (52297528971882158864761) (3882226812330883837835641) := rfl
  have hBridge2 : q11EdgeS001G008082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G008082P03LogY = N3.frac (-228686529931) (1970336725621) := rfl
  have hInt4 : (1970336725621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1970336725621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3882226812330883837835641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-228686529931 : Int) * (-228686529931 : Int) * (3882226812330883837835641 : Int) = (52297528971882158864761 : Int) * 1970336725621 * 1970336725621 := rfl
  have hBridge8 : (q11EdgeS001G008082P03LogY * q11EdgeS001G008082P03LogY) = N3.frac (52297528971882158864761) (3882226812330883837835641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P03LogY ^ 2) = (q11EdgeS001G008082P03LogY * q11EdgeS001G008082P03LogY) := pow_two q11EdgeS001G008082P03LogY
  have hBridge10 : (q11EdgeS001G008082P03LogY ^ 2) = N3.frac (52297528971882158864761) (3882226812330883837835641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3882226812330883837835641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3882226812330883837835641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (52297528971882158864761 : Int) * (3882226812330883837835641 : Int) = (52297528971882158864761 : Int) * 1 * 3882226812330883837835641 := rfl
  have hBridge15 : (q11EdgeS001G008082P03LogP0 * (q11EdgeS001G008082P03LogY ^ 2)) = N3.frac (52297528971882158864761) (3882226812330883837835641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3882226812330883837835641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3882226812330883837835641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52297528971882158864761 : Int) * 3882226812330883837835641 = (52297528971882158864761 : Int) * 3882226812330883837835641 := rfl
  have hBridge19 : (q11EdgeS001G008082P03LogP0 * (q11EdgeS001G008082P03LogY ^ 2)) = q11EdgeS001G008082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P03LogY ^ 2) 0 q11EdgeS001G008082P03LogP0 q11EdgeS001G008082P03LogP1 q11EdgeS001G008082P03LogP0_exact hBridge19
theorem q11EdgeS001G008082P03LogP2_exact : (q11EdgeS001G008082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G008082P03LogP2 := by
  have hBridge1 : q11EdgeS001G008082P03LogP2 = N3.frac (2735031536564853776415503941244538416287587121) (15071685022380815557915455192953826770567329880881) := rfl
  have hBridge2 : q11EdgeS001G008082P03LogP1 = N3.frac (52297528971882158864761) (3882226812330883837835641) := rfl
  have hBridge3 : q11EdgeS001G008082P03LogY = N3.frac (-228686529931) (1970336725621) := rfl
  have hInt4 : (1970336725621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1970336725621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3882226812330883837835641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-228686529931 : Int) * (-228686529931 : Int) * (3882226812330883837835641 : Int) = (52297528971882158864761 : Int) * 1970336725621 * 1970336725621 := rfl
  have hBridge8 : (q11EdgeS001G008082P03LogY * q11EdgeS001G008082P03LogY) = N3.frac (52297528971882158864761) (3882226812330883837835641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P03LogY ^ 2) = (q11EdgeS001G008082P03LogY * q11EdgeS001G008082P03LogY) := pow_two q11EdgeS001G008082P03LogY
  have hBridge10 : (q11EdgeS001G008082P03LogY ^ 2) = N3.frac (52297528971882158864761) (3882226812330883837835641) := hBridge9.trans hBridge8
  have hInt11 : (3882226812330883837835641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3882226812330883837835641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15071685022380815557915455192953826770567329880881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52297528971882158864761 : Int) * (52297528971882158864761 : Int) * (15071685022380815557915455192953826770567329880881 : Int) = (2735031536564853776415503941244538416287587121 : Int) * 3882226812330883837835641 * 3882226812330883837835641 := rfl
  have hBridge15 : (q11EdgeS001G008082P03LogP1 * (q11EdgeS001G008082P03LogY ^ 2)) = N3.frac (2735031536564853776415503941244538416287587121) (15071685022380815557915455192953826770567329880881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15071685022380815557915455192953826770567329880881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15071685022380815557915455192953826770567329880881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2735031536564853776415503941244538416287587121 : Int) * 15071685022380815557915455192953826770567329880881 = (2735031536564853776415503941244538416287587121 : Int) * 15071685022380815557915455192953826770567329880881 := rfl
  have hBridge19 : (q11EdgeS001G008082P03LogP1 * (q11EdgeS001G008082P03LogY ^ 2)) = q11EdgeS001G008082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P03LogY ^ 2) 1 q11EdgeS001G008082P03LogP1 q11EdgeS001G008082P03LogP2 q11EdgeS001G008082P03LogP1_exact hBridge19
theorem q11EdgeS001G008082P03LogP3_exact : (q11EdgeS001G008082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G008082P03LogP3 := by
  have hBridge1 : q11EdgeS001G008082P03LogP3 = N3.frac (143035391022511818507850158769855594293970548982987693177757244343081) (58511699700892599216221432050049668396178026973378749915586312329386279721) := rfl
  have hBridge2 : q11EdgeS001G008082P03LogP2 = N3.frac (2735031536564853776415503941244538416287587121) (15071685022380815557915455192953826770567329880881) := rfl
  have hBridge3 : q11EdgeS001G008082P03LogY = N3.frac (-228686529931) (1970336725621) := rfl
  have hInt4 : (1970336725621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1970336725621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3882226812330883837835641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-228686529931 : Int) * (-228686529931 : Int) * (3882226812330883837835641 : Int) = (52297528971882158864761 : Int) * 1970336725621 * 1970336725621 := rfl
  have hBridge8 : (q11EdgeS001G008082P03LogY * q11EdgeS001G008082P03LogY) = N3.frac (52297528971882158864761) (3882226812330883837835641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P03LogY ^ 2) = (q11EdgeS001G008082P03LogY * q11EdgeS001G008082P03LogY) := pow_two q11EdgeS001G008082P03LogY
  have hBridge10 : (q11EdgeS001G008082P03LogY ^ 2) = N3.frac (52297528971882158864761) (3882226812330883837835641) := hBridge9.trans hBridge8
  have hInt11 : (15071685022380815557915455192953826770567329880881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3882226812330883837835641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58511699700892599216221432050049668396178026973378749915586312329386279721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2735031536564853776415503941244538416287587121 : Int) * (52297528971882158864761 : Int) * (58511699700892599216221432050049668396178026973378749915586312329386279721 : Int) = (143035391022511818507850158769855594293970548982987693177757244343081 : Int) * 15071685022380815557915455192953826770567329880881 * 3882226812330883837835641 := rfl
  have hBridge15 : (q11EdgeS001G008082P03LogP2 * (q11EdgeS001G008082P03LogY ^ 2)) = N3.frac (143035391022511818507850158769855594293970548982987693177757244343081) (58511699700892599216221432050049668396178026973378749915586312329386279721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58511699700892599216221432050049668396178026973378749915586312329386279721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58511699700892599216221432050049668396178026973378749915586312329386279721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (143035391022511818507850158769855594293970548982987693177757244343081 : Int) * 58511699700892599216221432050049668396178026973378749915586312329386279721 = (143035391022511818507850158769855594293970548982987693177757244343081 : Int) * 58511699700892599216221432050049668396178026973378749915586312329386279721 := rfl
  have hBridge19 : (q11EdgeS001G008082P03LogP2 * (q11EdgeS001G008082P03LogY ^ 2)) = q11EdgeS001G008082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P03LogY ^ 2) 2 q11EdgeS001G008082P03LogP2 q11EdgeS001G008082P03LogP3 q11EdgeS001G008082P03LogP2_exact hBridge19
theorem q11EdgeS001G008082P03LogP4_exact : (q11EdgeS001G008082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G008082P03LogP4 := by
  have hBridge1 : q11EdgeS001G008082P03LogP4 = N3.frac (7480397506004305079769252426003063429102456495388847518898218905353128976145387024165068641) (227155689413858204764902899637059081159349078660550769801623578689743407724236281162480449649336161) := rfl
  have hBridge2 : q11EdgeS001G008082P03LogP3 = N3.frac (143035391022511818507850158769855594293970548982987693177757244343081) (58511699700892599216221432050049668396178026973378749915586312329386279721) := rfl
  have hBridge3 : q11EdgeS001G008082P03LogY = N3.frac (-228686529931) (1970336725621) := rfl
  have hInt4 : (1970336725621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1970336725621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3882226812330883837835641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-228686529931 : Int) * (-228686529931 : Int) * (3882226812330883837835641 : Int) = (52297528971882158864761 : Int) * 1970336725621 * 1970336725621 := rfl
  have hBridge8 : (q11EdgeS001G008082P03LogY * q11EdgeS001G008082P03LogY) = N3.frac (52297528971882158864761) (3882226812330883837835641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P03LogY ^ 2) = (q11EdgeS001G008082P03LogY * q11EdgeS001G008082P03LogY) := pow_two q11EdgeS001G008082P03LogY
  have hBridge10 : (q11EdgeS001G008082P03LogY ^ 2) = N3.frac (52297528971882158864761) (3882226812330883837835641) := hBridge9.trans hBridge8
  have hInt11 : (58511699700892599216221432050049668396178026973378749915586312329386279721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3882226812330883837835641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (227155689413858204764902899637059081159349078660550769801623578689743407724236281162480449649336161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (143035391022511818507850158769855594293970548982987693177757244343081 : Int) * (52297528971882158864761 : Int) * (227155689413858204764902899637059081159349078660550769801623578689743407724236281162480449649336161 : Int) = (7480397506004305079769252426003063429102456495388847518898218905353128976145387024165068641 : Int) * 58511699700892599216221432050049668396178026973378749915586312329386279721 * 3882226812330883837835641 := rfl
  have hBridge15 : (q11EdgeS001G008082P03LogP3 * (q11EdgeS001G008082P03LogY ^ 2)) = N3.frac (7480397506004305079769252426003063429102456495388847518898218905353128976145387024165068641) (227155689413858204764902899637059081159349078660550769801623578689743407724236281162480449649336161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (227155689413858204764902899637059081159349078660550769801623578689743407724236281162480449649336161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (227155689413858204764902899637059081159349078660550769801623578689743407724236281162480449649336161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7480397506004305079769252426003063429102456495388847518898218905353128976145387024165068641 : Int) * 227155689413858204764902899637059081159349078660550769801623578689743407724236281162480449649336161 = (7480397506004305079769252426003063429102456495388847518898218905353128976145387024165068641 : Int) * 227155689413858204764902899637059081159349078660550769801623578689743407724236281162480449649336161 := rfl
  have hBridge19 : (q11EdgeS001G008082P03LogP3 * (q11EdgeS001G008082P03LogY ^ 2)) = q11EdgeS001G008082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P03LogY ^ 2) 3 q11EdgeS001G008082P03LogP3 q11EdgeS001G008082P03LogP4 q11EdgeS001G008082P03LogP3_exact hBridge19
theorem q11EdgeS001G008082P03LogP5_exact : (q11EdgeS001G008082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G008082P03LogP5 := by
  have hBridge1 : q11EdgeS001G008082P03LogP5 = N3.frac (391206305291455190331812718194255192686192830686190679861009689561536553898514130167695783205825535437216201059801) (881869908015987033203950484771564472157193277768798764419800461006959931241610253165278739634209724079702710879950675914201) := rfl
  have hBridge2 : q11EdgeS001G008082P03LogP4 = N3.frac (7480397506004305079769252426003063429102456495388847518898218905353128976145387024165068641) (227155689413858204764902899637059081159349078660550769801623578689743407724236281162480449649336161) := rfl
  have hBridge3 : q11EdgeS001G008082P03LogY = N3.frac (-228686529931) (1970336725621) := rfl
  have hInt4 : (1970336725621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1970336725621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3882226812330883837835641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-228686529931 : Int) * (-228686529931 : Int) * (3882226812330883837835641 : Int) = (52297528971882158864761 : Int) * 1970336725621 * 1970336725621 := rfl
  have hBridge8 : (q11EdgeS001G008082P03LogY * q11EdgeS001G008082P03LogY) = N3.frac (52297528971882158864761) (3882226812330883837835641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P03LogY ^ 2) = (q11EdgeS001G008082P03LogY * q11EdgeS001G008082P03LogY) := pow_two q11EdgeS001G008082P03LogY
  have hBridge10 : (q11EdgeS001G008082P03LogY ^ 2) = N3.frac (52297528971882158864761) (3882226812330883837835641) := hBridge9.trans hBridge8
  have hInt11 : (227155689413858204764902899637059081159349078660550769801623578689743407724236281162480449649336161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3882226812330883837835641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (881869908015987033203950484771564472157193277768798764419800461006959931241610253165278739634209724079702710879950675914201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7480397506004305079769252426003063429102456495388847518898218905353128976145387024165068641 : Int) * (52297528971882158864761 : Int) * (881869908015987033203950484771564472157193277768798764419800461006959931241610253165278739634209724079702710879950675914201 : Int) = (391206305291455190331812718194255192686192830686190679861009689561536553898514130167695783205825535437216201059801 : Int) * 227155689413858204764902899637059081159349078660550769801623578689743407724236281162480449649336161 * 3882226812330883837835641 := rfl
  have hBridge15 : (q11EdgeS001G008082P03LogP4 * (q11EdgeS001G008082P03LogY ^ 2)) = N3.frac (391206305291455190331812718194255192686192830686190679861009689561536553898514130167695783205825535437216201059801) (881869908015987033203950484771564472157193277768798764419800461006959931241610253165278739634209724079702710879950675914201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (881869908015987033203950484771564472157193277768798764419800461006959931241610253165278739634209724079702710879950675914201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (881869908015987033203950484771564472157193277768798764419800461006959931241610253165278739634209724079702710879950675914201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (391206305291455190331812718194255192686192830686190679861009689561536553898514130167695783205825535437216201059801 : Int) * 881869908015987033203950484771564472157193277768798764419800461006959931241610253165278739634209724079702710879950675914201 = (391206305291455190331812718194255192686192830686190679861009689561536553898514130167695783205825535437216201059801 : Int) * 881869908015987033203950484771564472157193277768798764419800461006959931241610253165278739634209724079702710879950675914201 := rfl
  have hBridge19 : (q11EdgeS001G008082P03LogP4 * (q11EdgeS001G008082P03LogY ^ 2)) = q11EdgeS001G008082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P03LogY ^ 2) 4 q11EdgeS001G008082P03LogP4 q11EdgeS001G008082P03LogP5 q11EdgeS001G008082P03LogP4_exact hBridge19
theorem q11EdgeS001G008082P03LogP6_exact : (q11EdgeS001G008082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G008082P03LogP6 := by
  have hBridge1 : q11EdgeS001G008082P03LogP6 = N3.frac (20459123084962854525289550030647132835658862645155536067298607547941941307793871834535852624394648090167459250058623320711802175232572561) (3423619001887435084584804334993722249368090929705440786239677055291259787286734037683150168990035321363321870400102602106580312796879172440855837841) := rfl
  have hBridge2 : q11EdgeS001G008082P03LogP5 = N3.frac (391206305291455190331812718194255192686192830686190679861009689561536553898514130167695783205825535437216201059801) (881869908015987033203950484771564472157193277768798764419800461006959931241610253165278739634209724079702710879950675914201) := rfl
  have hBridge3 : q11EdgeS001G008082P03LogY = N3.frac (-228686529931) (1970336725621) := rfl
  have hInt4 : (1970336725621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1970336725621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3882226812330883837835641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-228686529931 : Int) * (-228686529931 : Int) * (3882226812330883837835641 : Int) = (52297528971882158864761 : Int) * 1970336725621 * 1970336725621 := rfl
  have hBridge8 : (q11EdgeS001G008082P03LogY * q11EdgeS001G008082P03LogY) = N3.frac (52297528971882158864761) (3882226812330883837835641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P03LogY ^ 2) = (q11EdgeS001G008082P03LogY * q11EdgeS001G008082P03LogY) := pow_two q11EdgeS001G008082P03LogY
  have hBridge10 : (q11EdgeS001G008082P03LogY ^ 2) = N3.frac (52297528971882158864761) (3882226812330883837835641) := hBridge9.trans hBridge8
  have hInt11 : (881869908015987033203950484771564472157193277768798764419800461006959931241610253165278739634209724079702710879950675914201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3882226812330883837835641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3423619001887435084584804334993722249368090929705440786239677055291259787286734037683150168990035321363321870400102602106580312796879172440855837841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (391206305291455190331812718194255192686192830686190679861009689561536553898514130167695783205825535437216201059801 : Int) * (52297528971882158864761 : Int) * (3423619001887435084584804334993722249368090929705440786239677055291259787286734037683150168990035321363321870400102602106580312796879172440855837841 : Int) = (20459123084962854525289550030647132835658862645155536067298607547941941307793871834535852624394648090167459250058623320711802175232572561 : Int) * 881869908015987033203950484771564472157193277768798764419800461006959931241610253165278739634209724079702710879950675914201 * 3882226812330883837835641 := rfl
  have hBridge15 : (q11EdgeS001G008082P03LogP5 * (q11EdgeS001G008082P03LogY ^ 2)) = N3.frac (20459123084962854525289550030647132835658862645155536067298607547941941307793871834535852624394648090167459250058623320711802175232572561) (3423619001887435084584804334993722249368090929705440786239677055291259787286734037683150168990035321363321870400102602106580312796879172440855837841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3423619001887435084584804334993722249368090929705440786239677055291259787286734037683150168990035321363321870400102602106580312796879172440855837841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3423619001887435084584804334993722249368090929705440786239677055291259787286734037683150168990035321363321870400102602106580312796879172440855837841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20459123084962854525289550030647132835658862645155536067298607547941941307793871834535852624394648090167459250058623320711802175232572561 : Int) * 3423619001887435084584804334993722249368090929705440786239677055291259787286734037683150168990035321363321870400102602106580312796879172440855837841 = (20459123084962854525289550030647132835658862645155536067298607547941941307793871834535852624394648090167459250058623320711802175232572561 : Int) * 3423619001887435084584804334993722249368090929705440786239677055291259787286734037683150168990035321363321870400102602106580312796879172440855837841 := rfl
  have hBridge19 : (q11EdgeS001G008082P03LogP5 * (q11EdgeS001G008082P03LogY ^ 2)) = q11EdgeS001G008082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P03LogY ^ 2) 5 q11EdgeS001G008082P03LogP5 q11EdgeS001G008082P03LogP6 q11EdgeS001G008082P03LogP5_exact hBridge19
def q11EdgeS001G008082P03LogPositive : QI := ⟨((1267862389917 : Rat) / 1099511627776), ((1267862389923 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G008082P03LogPositive_exact : logPos q11EdgeS001G008082P03LogArgument q11EdgeS001G008082P03LogK = q11EdgeS001G008082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G008082P03LogArgument q11EdgeS001G008082P03LogK q11EdgeS001G008082P03LogDown q11EdgeS001G008082P03LogUp q11EdgeS001G008082P03LogY q11EdgeS001G008082P03LogH0 q11EdgeS001G008082P03LogP6 q11EdgeS001G008082P03LogPositive
    q11EdgeS001G008082P03LogDown_exact q11EdgeS001G008082P03LogUp_exact q11EdgeS001G008082P03LogY_exact q11EdgeS001G008082P03LogH0_exact q11EdgeS001G008082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P03LogDown = N3.frac (870825097845) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G008082P03LogUp = N3.frac (435412548923) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G008082P03LogY = N3.frac (-228686529931) (1970336725621) := rfl
  have hBridge7 : q11EdgeS001G008082P03LogH0 = N3.frac (3069512243255592550609816624385662472675957949027038558948335302421668883311025876045997312504805020381436317799706410436364428) (3055679231275395070051688429733470896024674707468887718714608597389116161752179527217690832832536693936169893199029092042706465) := rfl
  have hBridge8 : q11EdgeS001G008082P03LogP6 = N3.frac (20459123084962854525289550030647132835658862645155536067298607547941941307793871834535852624394648090167459250058623320711802175232572561) (3423619001887435084584804334993722249368090929705440786239677055291259787286734037683150168990035321363321870400102602106580312796879172440855837841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (870825097845 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 870825097844 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G008082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1970336725621 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1970336725620 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-228686529931 : Int) * 1 < (0 : Int) * 1970336725621 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 228686529930 rfl
  have hBridge16 : q11EdgeS001G008082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G008082P03LogY) = N3.frac (228686529931) (1970336725621) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-228686529931) (1970336725621))
  have hInt18 : (1970336725621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3055679231275395070051688429733470896024674707468887718714608597389116161752179527217690832832536693936169893199029092042706465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6020717011099256298028809699863538183020558508735904260423042386758286627770000807718256804027968830161525633343736258071746882542947839765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-228686529931 : Int) * (3069512243255592550609816624385662472675957949027038558948335302421668883311025876045997312504805020381436317799706410436364428 : Int) * (6020717011099256298028809699863538183020558508735904260423042386758286627770000807718256804027968830161525633343736258071746882542947839765 : Int) = (-701956103490841018708172461774993185544873927174269225739229589019876917866278265384708460338875653874778401527272988093268224534645694468 : Int) * 1970336725621 * 3055679231275395070051688429733470896024674707468887718714608597389116161752179527217690832832536693936169893199029092042706465 := rfl
  have hBridge22 : (q11EdgeS001G008082P03LogY * q11EdgeS001G008082P03LogH0) = N3.frac (-701956103490841018708172461774993185544873927174269225739229589019876917866278265384708460338875653874778401527272988093268224534645694468) (6020717011099256298028809699863538183020558508735904260423042386758286627770000807718256804027968830161525633343736258071746882542947839765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6020717011099256298028809699863538183020558508735904260423042386758286627770000807718256804027968830161525633343736258071746882542947839765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6020717011099256298028809699863538183020558508735904260423042386758286627770000807718256804027968830161525633343736258071746882542947839765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-701956103490841018708172461774993185544873927174269225739229589019876917866278265384708460338875653874778401527272988093268224534645694468 : Int) * (6020717011099256298028809699863538183020558508735904260423042386758286627770000807718256804027968830161525633343736258071746882542947839765 : Int) = (-1403912206981682037416344923549986371089747854348538451478459178039753835732556530769416920677751307749556803054545976186536449069291388936 : Int) * 1 * 6020717011099256298028809699863538183020558508735904260423042386758286627770000807718256804027968830161525633343736258071746882542947839765 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G008082P03LogY * q11EdgeS001G008082P03LogH0)) = N3.frac (-1403912206981682037416344923549986371089747854348538451478459178039753835732556530769416920677751307749556803054545976186536449069291388936) (6020717011099256298028809699863538183020558508735904260423042386758286627770000807718256804027968830161525633343736258071746882542947839765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1970336725621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3423619001887435084584804334993722249368090929705440786239677055291259787286734037683150168990035321363321870400102602106580312796879172440855837841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6745682253952725063383018545704497084410659118795607880787989082435064181742612507659706529052259007672142083811635482217121270373864873094688113814538486024261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (228686529931 : Int) * (20459123084962854525289550030647132835658862645155536067298607547941941307793871834535852624394648090167459250058623320711802175232572561 : Int) * (6745682253952725063383018545704497084410659118795607880787989082435064181742612507659706529052259007672142083811635482217121270373864873094688113814538486024261 : Int) = (4678725863731370887420827479525107510521233396406779331004633045327047278335048554866961140681231591228292656590754175536614160371274611857255823291 : Int) * 1970336725621 * 3423619001887435084584804334993722249368090929705440786239677055291259787286734037683150168990035321363321870400102602106580312796879172440855837841 := rfl
  have hBridge32 : ((-q11EdgeS001G008082P03LogY) * q11EdgeS001G008082P03LogP6) = N3.frac (4678725863731370887420827479525107510521233396406779331004633045327047278335048554866961140681231591228292656590754175536614160371274611857255823291) (6745682253952725063383018545704497084410659118795607880787989082435064181742612507659706529052259007672142083811635482217121270373864873094688113814538486024261) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1970336725621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1970336725621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3882226812330883837835641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-228686529931 : Int) * (-228686529931 : Int) * (3882226812330883837835641 : Int) = (52297528971882158864761 : Int) * 1970336725621 * 1970336725621 := rfl
  have hBridge37 : (q11EdgeS001G008082P03LogY * q11EdgeS001G008082P03LogY) = N3.frac (52297528971882158864761) (3882226812330883837835641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G008082P03LogY ^ 2) = (q11EdgeS001G008082P03LogY * q11EdgeS001G008082P03LogY) := pow_two q11EdgeS001G008082P03LogY
  have hBridge39 : (q11EdgeS001G008082P03LogY ^ 2) = N3.frac (52297528971882158864761) (3882226812330883837835641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3882226812330883837835641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3882226812330883837835641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3882226812330883837835641 - (52297528971882158864761 : Int) * 1) * (3882226812330883837835641 : Int) = (3829929283359001678970880 : Int) * 1 * 3882226812330883837835641 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G008082P03LogY ^ 2)) = N3.frac (3829929283359001678970880) (3882226812330883837835641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6745682253952725063383018545704497084410659118795607880787989082435064181742612507659706529052259007672142083811635482217121270373864873094688113814538486024261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3882226812330883837835641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6654811078680151581799678157120422141518888243505747360676200617112989706688173262523544345357073045230978290895427356610523686797449428605613314101127654932480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3829929283359001678970880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4678725863731370887420827479525107510521233396406779331004633045327047278335048554866961140681231591228292656590754175536614160371274611857255823291 : Int) * 3882226812330883837835641 * (6654811078680151581799678157120422141518888243505747360676200617112989706688173262523544345357073045230978290895427356610523686797449428605613314101127654932480 : Int) = (4678725863731370887420827479525107510521233396406779331004633045327047278335048554866961140681231591228292656590754175536614160371274611857255823291 : Int) * 6745682253952725063383018545704497084410659118795607880787989082435064181742612507659706529052259007672142083811635482217121270373864873094688113814538486024261 * (3829929283359001678970880 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G008082P03LogY) * q11EdgeS001G008082P03LogP6) / ((1 : Rat) - (q11EdgeS001G008082P03LogY ^ 2))) = N3.frac (4678725863731370887420827479525107510521233396406779331004633045327047278335048554866961140681231591228292656590754175536614160371274611857255823291) (6654811078680151581799678157120422141518888243505747360676200617112989706688173262523544345357073045230978290895427356610523686797449428605613314101127654932480) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6654811078680151581799678157120422141518888243505747360676200617112989706688173262523544345357073045230978290895427356610523686797449428605613314101127654932480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3327405539340075790899839078560211070759444121752873680338100308556494853344086631261772172678536522615489145447713678305261843398724714302806657050563827466240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4678725863731370887420827479525107510521233396406779331004633045327047278335048554866961140681231591228292656590754175536614160371274611857255823291 : Int) * (3327405539340075790899839078560211070759444121752873680338100308556494853344086631261772172678536522615489145447713678305261843398724714302806657050563827466240 : Int) = (4678725863731370887420827479525107510521233396406779331004633045327047278335048554866961140681231591228292656590754175536614160371274611857255823291 : Int) * 1 * 6654811078680151581799678157120422141518888243505747360676200617112989706688173262523544345357073045230978290895427356610523686797449428605613314101127654932480 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G008082P03LogY) * q11EdgeS001G008082P03LogP6) / ((1 : Rat) - (q11EdgeS001G008082P03LogY ^ 2)))) = N3.frac (4678725863731370887420827479525107510521233396406779331004633045327047278335048554866961140681231591228292656590754175536614160371274611857255823291) (3327405539340075790899839078560211070759444121752873680338100308556494853344086631261772172678536522615489145447713678305261843398724714302806657050563827466240) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G008082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G008082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G008082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G008082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((435412548923 : Int) * 1099511627776 - (870825097845 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G008082P03LogUp - q11EdgeS001G008082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (870825097845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (870825097845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (870825097845 : Int) = (1 : Int) * 1099511627776 * (870825097845 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G008082P03LogUp - q11EdgeS001G008082P03LogDown) / q11EdgeS001G008082P03LogDown) = N3.frac (1) (870825097845) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6020717011099256298028809699863538183020558508735904260423042386758286627770000807718256804027968830161525633343736258071746882542947839765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3327405539340075790899839078560211070759444121752873680338100308556494853344086631261772172678536522615489145447713678305261843398724714302806657050563827466240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (28467802947687315099920845449904028049830799708330141487337080417650011523054963400795161921805256915710296022163772581056129104633533666812901399210379412766720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1403912206981682037416344923549986371089747854348538451478459178039753835732556530769416920677751307749556803054545976186536449069291388936 : Int) * 3327405539340075790899839078560211070759444121752873680338100308556494853344086631261772172678536522615489145447713678305261843398724714302806657050563827466240 - (4678725863731370887420827479525107510521233396406779331004633045327047278335048554866961140681231591228292656590754175536614160371274611857255823291 : Int) * 6020717011099256298028809699863538183020558508735904260423042386758286627770000807718256804027968830161525633343736258071746882542947839765) * (28467802947687315099920845449904028049830799708330141487337080417650011523054963400795161921805256915710296022163772581056129104633533666812901399210379412766720 : Int) = (-6638128978786088258476243130853848790109440378985628873182177442242744812506154661476176085971283667956556150511212388021725658027775489211263210517949433522951 : Int) * 6020717011099256298028809699863538183020558508735904260423042386758286627770000807718256804027968830161525633343736258071746882542947839765 * 3327405539340075790899839078560211070759444121752873680338100308556494853344086631261772172678536522615489145447713678305261843398724714302806657050563827466240 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G008082P03LogY * q11EdgeS001G008082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082P03LogY) * q11EdgeS001G008082P03LogP6) / ((1 : Rat) - (q11EdgeS001G008082P03LogY ^ 2))))) = N3.frac (-6638128978786088258476243130853848790109440378985628873182177442242744812506154661476176085971283667956556150511212388021725658027775489211263210517949433522951) (28467802947687315099920845449904028049830799708330141487337080417650011523054963400795161921805256915710296022163772581056129104633533666812901399210379412766720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G008082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (28467802947687315099920845449904028049830799708330141487337080417650011523054963400795161921805256915710296022163772581056129104633533666812901399210379412766720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2714901251572352895729145569792177968009071322281850956662853280797005798631187763289943878345990840502767183510186441522229109252313009911813869401014272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6638128978786088258476243130853848790109440378985628873182177442242744812506154661476176085971283667956556150511212388021725658027775489211263210517949433522951 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 28467802947687315099920845449904028049830799708330141487337080417650011523054963400795161921805256915710296022163772581056129104633533666812901399210379412766720) * (2714901251572352895729145569792177968009071322281850956662853280797005798631187763289943878345990840502767183510186441522229109252313009911813869401014272000000000000000000000 : Int) = (3130590984446052281190564918438155745693425305328025795275705090965329244567570271647818586599905020230040026160623753199133378854039377998183014808538562422981377717824514473 : Int) * 28467802947687315099920845449904028049830799708330141487337080417650011523054963400795161921805256915710296022163772581056129104633533666812901399210379412766720 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G008082P03LogY * q11EdgeS001G008082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082P03LogY) * q11EdgeS001G008082P03LogP6) / ((1 : Rat) - (q11EdgeS001G008082P03LogY ^ 2))))) + ((q11EdgeS001G008082P03LogK : Rat) * L2.lo)) = N3.frac (3130590984446052281190564918438155745693425305328025795275705090965329244567570271647818586599905020230040026160623753199133378854039377998183014808538562422981377717824514473) (2714901251572352895729145569792177968009071322281850956662853280797005798631187763289943878345990840502767183510186441522229109252313009911813869401014272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6020717011099256298028809699863538183020558508735904260423042386758286627770000807718256804027968830161525633343736258071746882542947839765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3327405539340075790899839078560211070759444121752873680338100308556494853344086631261772172678536522615489145447713678305261843398724714302806657050563827466240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (51242045305837167179857521809827250489695439474994254677206744751770020741498934121431291459249462448278532839894790645901032388340360600263222518578682942980096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1403912206981682037416344923549986371089747854348538451478459178039753835732556530769416920677751307749556803054545976186536449069291388936 : Int) * 3327405539340075790899839078560211070759444121752873680338100308556494853344086631261772172678536522615489145447713678305261843398724714302806657050563827466240 + (4678725863731370887420827479525107510521233396406779331004633045327047278335048554866961140681231591228292656590754175536614160371274611857255823291 : Int) * 6020717011099256298028809699863538183020558508735904260423042386758286627770000807718256804027968830161525633343736258071746882542947839765) * (51242045305837167179857521809827250489695439474994254677206744751770020741498934121431291459249462448278532839894790645901032388340360600263222518578682942980096 : Int) = (-11948632161670854108654311412204366335827619370850077983118590592641997964715005334484397459258408199188819137910350884616110955843468164440838520887105500983949 : Int) * 6020717011099256298028809699863538183020558508735904260423042386758286627770000807718256804027968830161525633343736258071746882542947839765 * 3327405539340075790899839078560211070759444121752873680338100308556494853344086631261772172678536522615489145447713678305261843398724714302806657050563827466240 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G008082P03LogY * q11EdgeS001G008082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082P03LogY) * q11EdgeS001G008082P03LogP6) / ((1 : Rat) - (q11EdgeS001G008082P03LogY ^ 2))))) = N3.frac (-11948632161670854108654311412204366335827619370850077983118590592641997964715005334484397459258408199188819137910350884616110955843468164440838520887105500983949) (51242045305837167179857521809827250489695439474994254677206744751770020741498934121431291459249462448278532839894790645901032388340360600263222518578682942980096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (51242045305837167179857521809827250489695439474994254677206744751770020741498934121431291459249462448278532839894790645901032388340360600263222518578682942980096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (870825097845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (256210226529185835899287609049136252448477197374971273386033723758850103707494670607156457296247312241392664199473953229505161941701803001316112592893414714900480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-11948632161670854108654311412204366335827619370850077983118590592641997964715005334484397459258408199188819137910350884616110955843468164440838520887105500983949 : Int) * 870825097845 + (1 : Int) * 51242045305837167179857521809827250489695439474994254677206744751770020741498934121431291459249462448278532839894790645901032388340360600263222518578682942980096) * (256210226529185835899287609049136252448477197374971273386033723758850103707494670607156457296247312241392664199473953229505161941701803001316112592893414714900480 : Int) = (-59743160808060055060549228316517446064327399215464449307130159131677855034728677877846157634379368314922318825468114888230540521668625371812163712989772928416961 : Int) * 51242045305837167179857521809827250489695439474994254677206744751770020741498934121431291459249462448278532839894790645901032388340360600263222518578682942980096 * 870825097845 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G008082P03LogY * q11EdgeS001G008082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082P03LogY) * q11EdgeS001G008082P03LogP6) / ((1 : Rat) - (q11EdgeS001G008082P03LogY ^ 2))))) + ((q11EdgeS001G008082P03LogUp - q11EdgeS001G008082P03LogDown) / q11EdgeS001G008082P03LogDown)) = N3.frac (-59743160808060055060549228316517446064327399215464449307130159131677855034728677877846157634379368314922318825468114888230540521668625371812163712989772928416961) (256210226529185835899287609049136252448477197374971273386033723758850103707494670607156457296247312241392664199473953229505161941701803001316112592893414714900480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G008082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (256210226529185835899287609049136252448477197374971273386033723758850103707494670607156457296247312241392664199473953229505161941701803001316112592893414714900480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (24434111264151176061562310128129601712081641900536658609965679527173052187680689869609494905113917564524904651591677973700061983270817089206324824609128448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-59743160808060055060549228316517446064327399215464449307130159131677855034728677877846157634379368314922318825468114888230540521668625371812163712989772928416961 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 256210226529185835899287609049136252448477197374971273386033723758850103707494670607156457296247312241392664199473953229505161941701803001316112592893414714900480) * (24434111264151176061562310128129601712081641900536658609965679527173052187680689869609494905113917564524904651591677973700061983270817089206324824609128448000000000000000000000 : Int) = (28175318860111243608322180014294075836764980447756965725330160996916035446190871466413650450745540106034002302756451641612613591847714373749948813417835943804153549781025605903 : Int) * 256210226529185835899287609049136252448477197374971273386033723758850103707494670607156457296247312241392664199473953229505161941701803001316112592893414714900480 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G008082P03LogY * q11EdgeS001G008082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082P03LogY) * q11EdgeS001G008082P03LogP6) / ((1 : Rat) - (q11EdgeS001G008082P03LogY ^ 2))))) + ((q11EdgeS001G008082P03LogUp - q11EdgeS001G008082P03LogDown) / q11EdgeS001G008082P03LogDown)) + ((q11EdgeS001G008082P03LogK : Rat) * L2.hi)) = N3.frac (28175318860111243608322180014294075836764980447756965725330160996916035446190871466413650450745540106034002302756451641612613591847714373749948813417835943804153549781025605903) (24434111264151176061562310128129601712081641900536658609965679527173052187680689869609494905113917564524904651591677973700061983270817089206324824609128448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2714901251572352895729145569792177968009071322281850956662853280797005798631187763289943878345990840502767183510186441522229109252313009911813869401014272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1267862389917 : Int) * 2714901251572352895729145569792177968009071322281850956662853280797005798631187763289943878345990840502767183510186441522229109252313009911813869401014272000000000000000000000 ≤ (3130590984446052281190564918438155745693425305328025795275705090965329244567570271647818586599905020230040026160623753199133378854039377998183014808538562422981377717824514473 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1971444926966096295833820002211222318312560007149479865803254484020629783605591739457337984895556000437151652846466918476064308640725111254075591613345821460327917725100802048 rfl
  have hInt115 : (3130590984446052281190564918438155745693425305328025795275705090965329244567570271647818586599905020230040026160623753199133378854039377998183014808538562422981377717824514473 : Int) * 1099511627776 < ((1267862389917 : Int)+1) * 2714901251572352895729145569792177968009071322281850956662853280797005798631187763289943878345990840502767183510186441522229109252313009911813869401014272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 743456324606256599895325567580955649696511315132371090859598796776376015025596023832605893450434840065615530663719523046164800611587898657738277787668450539672082274899197951 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G008082P03LogY * q11EdgeS001G008082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082P03LogY) * q11EdgeS001G008082P03LogP6) / ((1 : Rat) - (q11EdgeS001G008082P03LogY ^ 2))))) + ((q11EdgeS001G008082P03LogK : Rat) * L2.lo))) = N3.frac (1267862389917) 1099511627776 := root129_rdn_cert (1267862389917 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (24434111264151176061562310128129601712081641900536658609965679527173052187680689869609494905113917564524904651591677973700061983270817089206324824609128448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1267862389923 : Int)-1) * 24434111264151176061562310128129601712081641900536658609965679527173052187680689869609494905113917564524904651591677973700061983270817089206324824609128448000000000000000000000 < (28175318860111243608322180014294075836764980447756965725330160996916035446190871466413650450745540106034002302756451641612613591847714373749948813417835943804153549781025605903 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1975572106610007591631404401239476469892513097100941028924162289769600535676152784490771735098255451678939133745300676909177308068202750557435024667430213584112305144204361727 rfl
  have hInt119 : (28175318860111243608322180014294075836764980447756965725330160996916035446190871466413650450745540106034002302756451641612613591847714373749948813417835943804153549781025605903 : Int) * 1099511627776 ≤ (1267862389923 : Int) * 24434111264151176061562310128129601712081641900536658609965679527173052187680689869609494905113917564524904651591677973700061983270817089206324824609128448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22458539157541168469930905726890125242189128803435717581041517237403451652004537085118723170015662112845965517846377296790884675202614338648889799941698234415887694855795638272 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G008082P03LogY * q11EdgeS001G008082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082P03LogY) * q11EdgeS001G008082P03LogP6) / ((1 : Rat) - (q11EdgeS001G008082P03LogY ^ 2))))) + ((q11EdgeS001G008082P03LogUp - q11EdgeS001G008082P03LogDown) / q11EdgeS001G008082P03LogDown)) + ((q11EdgeS001G008082P03LogK : Rat) * L2.hi))) = N3.frac (1267862389923) 1099511627776 := root129_rup_cert (1267862389923 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G008082P03LogPositive.lo = N3.frac (1267862389917) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G008082P03LogPositive.hi = N3.frac (1267862389923) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1267862389917 : Int) * 1099511627776 = (1267862389917 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G008082P03LogY * q11EdgeS001G008082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082P03LogY) * q11EdgeS001G008082P03LogP6) / ((1 : Rat) - (q11EdgeS001G008082P03LogY ^ 2))))) + ((q11EdgeS001G008082P03LogK : Rat) * L2.lo))) = q11EdgeS001G008082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1267862389923 : Int) * 1099511627776 = (1267862389923 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G008082P03LogY * q11EdgeS001G008082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082P03LogY) * q11EdgeS001G008082P03LogP6) / ((1 : Rat) - (q11EdgeS001G008082P03LogY ^ 2))))) + ((q11EdgeS001G008082P03LogUp - q11EdgeS001G008082P03LogDown) / q11EdgeS001G008082P03LogDown)) + ((q11EdgeS001G008082P03LogK : Rat) * L2.hi))) = q11EdgeS001G008082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G008082P03LogValue : QI := ⟨((1267862389917 : Rat) / 1099511627776), ((1267862389923 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G008082P03LogValue_exact : logI q11EdgeS001G008082P03LogArgument = q11EdgeS001G008082P03LogValue := by
  refine q11LogI082_exact q11EdgeS001G008082P03LogArgument q11EdgeS001G008082P03LogK q11EdgeS001G008082P03LogPositive q11EdgeS001G008082P03LogValue q11EdgeS001G008082P03LogK_exact q11EdgeS001G008082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P03LogArgument = N3.frac (310236825915510672974178018852902932935361) (97926954075603184570548309768894376562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97926954075603184570548309768894376562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97926954075603184570548309768894376562499 rfl
  have hInt7 : (0 : Int) * 97926954075603184570548309768894376562500 < (310236825915510672974178018852902932935361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310236825915510672974178018852902932935360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G008082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G008082P03LogPositive.lo = N3.frac (1267862389917) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G008082P03LogPositive.hi = N3.frac (1267862389923) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G008082P03LogValue.lo = N3.frac (1267862389917) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G008082P03LogValue.hi = N3.frac (1267862389923) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1267862389917 : Int) * 1099511627776 = (1267862389917 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G008082P03LogPositive.lo = q11EdgeS001G008082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1267862389923 : Int) * 1099511627776 = (1267862389923 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G008082P03LogPositive.hi = q11EdgeS001G008082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G008082P03AtanMagnitude : Rat := ((556351972681281411231 : Rat) / 26632844556250000000)
def q11EdgeS001G008082P03AtanReduced : Rat := ((26632844556250000000 : Rat) / 556351972681281411231)
def q11EdgeS001G008082P03AtanRatio : Rat := ((26632844556250000000 : Rat) / 556351972681281411231)
def q11EdgeS001G008082P03AtanDown : Rat := ((52634166333 : Rat) / 1099511627776)
def q11EdgeS001G008082P03AtanUp : Rat := ((26317083167 : Rat) / 549755813888)
def q11EdgeS001G008082P03AtanIndex : Nat := 0
theorem q11EdgeS001G008082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G008082P03AtanArgument = q11EdgeS001G008082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G008082P03AtanArgument = N3.frac (556351972681281411231) (26632844556250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (26632844556250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26632844556249999999 rfl
  have hInt5 : (0 : Int) * 26632844556250000000 ≤ (556351972681281411231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556351972681281411231 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G008082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G008082P03AtanMagnitude = N3.frac (556351972681281411231) (26632844556250000000) := rfl
  have hInt8 : (26632844556250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26632844556250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (556351972681281411231 : Int) * 26632844556250000000 = (556351972681281411231 : Int) * 26632844556250000000 := rfl
  have hBridge11 : q11EdgeS001G008082P03AtanArgument = q11EdgeS001G008082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G008082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G008082P03AtanMagnitude = q11EdgeS001G008082P03AtanReduced := by
  have hBridge1 : q11EdgeS001G008082P03AtanMagnitude = N3.frac (556351972681281411231) (26632844556250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (26632844556250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26632844556249999999 rfl
  have hInt5 : (1 : Int) * 26632844556250000000 < (556351972681281411231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 529719128125031411230 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G008082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (26632844556250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (556351972681281411231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (556351972681281411231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 26632844556250000000 * (556351972681281411231 : Int) = (26632844556250000000 : Int) * 1 * (556351972681281411231 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G008082P03AtanMagnitude) = N3.frac (26632844556250000000) (556351972681281411231) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G008082P03AtanReduced = N3.frac (26632844556250000000) (556351972681281411231) := rfl
  have hInt14 : (556351972681281411231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (556351972681281411231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (26632844556250000000 : Int) * 556351972681281411231 = (26632844556250000000 : Int) * 556351972681281411231 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G008082P03AtanMagnitude) = q11EdgeS001G008082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G008082P03AtanIndex_exact : atIdx q11EdgeS001G008082P03AtanReduced = q11EdgeS001G008082P03AtanIndex := by
  have hBridge1 : q11EdgeS001G008082P03AtanReduced = N3.frac (26632844556250000000) (556351972681281411231) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (556351972681281411231 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 556351972681281411230 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (26632844556250000000 : Int) * 8 < (1 : Int) * 556351972681281411231 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 343289216231281411230 rfl
  have hBridge13 : q11EdgeS001G008082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G008082P03AtanIndex]
theorem q11EdgeS001G008082P03AtanRatio_exact : (q11EdgeS001G008082P03AtanReduced - (q11EdgeS001G008082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G008082P03AtanReduced * ((q11EdgeS001G008082P03AtanIndex : Rat) / 4)) = q11EdgeS001G008082P03AtanRatio := by
  have hBridge1 : q11EdgeS001G008082P03AtanReduced = N3.frac (26632844556250000000) (556351972681281411231) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G008082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G008082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G008082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G008082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (556351972681281411231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (556351972681281411231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((26632844556250000000 : Int) * 1 - (0 : Int) * 556351972681281411231) * (556351972681281411231 : Int) = (26632844556250000000 : Int) * 556351972681281411231 * 1 := rfl
  have hBridge16 : (q11EdgeS001G008082P03AtanReduced - ((q11EdgeS001G008082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (26632844556250000000) (556351972681281411231) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (556351972681281411231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26632844556250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 556351972681281411231 * 1 := rfl
  have hBridge22 : (q11EdgeS001G008082P03AtanReduced * ((q11EdgeS001G008082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G008082P03AtanReduced * ((q11EdgeS001G008082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (556351972681281411231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (556351972681281411231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (26632844556250000000 : Int) * 1 * (556351972681281411231 : Int) = (26632844556250000000 : Int) * 556351972681281411231 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G008082P03AtanReduced - ((q11EdgeS001G008082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G008082P03AtanReduced * ((q11EdgeS001G008082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (26632844556250000000) (556351972681281411231) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G008082P03AtanRatio = N3.frac (26632844556250000000) (556351972681281411231) := rfl
  have hInt35 : (556351972681281411231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (556351972681281411231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (26632844556250000000 : Int) * 556351972681281411231 = (26632844556250000000 : Int) * 556351972681281411231 := rfl
  have hBridge38 : ((q11EdgeS001G008082P03AtanReduced - ((q11EdgeS001G008082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G008082P03AtanReduced * ((q11EdgeS001G008082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G008082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G008082P03AtanDown_exact : rdn q11EdgeS001G008082P03AtanRatio = q11EdgeS001G008082P03AtanDown := by
  have hBridge1 : q11EdgeS001G008082P03AtanRatio = N3.frac (26632844556250000000) (556351972681281411231) := rfl
  have hInt2 : 0 < (556351972681281411231 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (52634166333 : Int) * 556351972681281411231 ≤ (26632844556250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 548380100086571714077 rfl
  have hInt4 : (26632844556250000000 : Int) * 1099511627776 < ((52634166333 : Int)+1) * 556351972681281411231 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7971872594709697153 rfl
  have hBridge5 : (rdn q11EdgeS001G008082P03AtanRatio) = N3.frac (52634166333) 1099511627776 := root129_rdn_cert (52634166333 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G008082P03AtanDown = N3.frac (52634166333) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52634166333 : Int) * 1099511627776 = (52634166333 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G008082P03AtanRatio) = q11EdgeS001G008082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G008082P03AtanUp_exact : rup q11EdgeS001G008082P03AtanRatio = q11EdgeS001G008082P03AtanUp := by
  have hBridge1 : q11EdgeS001G008082P03AtanRatio = N3.frac (26632844556250000000) (556351972681281411231) := rfl
  have hInt2 : 0 < (556351972681281411231 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((52634166334 : Int)-1) * 556351972681281411231 < (26632844556250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 548380100086571714076 rfl
  have hInt4 : (26632844556250000000 : Int) * 1099511627776 ≤ (52634166334 : Int) * 556351972681281411231 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7971872594709697154 rfl
  have hBridge5 : (rup q11EdgeS001G008082P03AtanRatio) = N3.frac (52634166334) 1099511627776 := root129_rup_cert (52634166334 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G008082P03AtanUp = N3.frac (26317083167) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52634166334 : Int) * 549755813888 = (26317083167 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G008082P03AtanRatio) = q11EdgeS001G008082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G008082P03AtanH0 : Rat := ((141915405752993834805734341863050903314094514543619529192196081421235173571059414941634878800344992159466728302626364431411 : Rat) / (55 * 2 ^ 400))
def q11EdgeS001G008082P03AtanH1 : Rat := ((117318022686143665494015882110959285546159245106892247309168967870014657977245682222526472661489263 : Rat) / (165 * 2 ^ 320))
def q11EdgeS001G008082P03AtanH2 : Rat := ((19403561686167247538702336675601372017692788408830296231884841091033565251 : Rat) / (55 * 2 ^ 240))
def q11EdgeS001G008082P03AtanH3 : Rat := ((16047917859460046521519359288608206178932904596791 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G008082P03AtanH4 : Rat := ((13273250816570791725765935 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G008082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G008082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G008082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G008082P03AtanP1 : Rat := ((2770355465569910666889 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G008082P03AtanP2 : Rat := ((7674869405613076486480269565003864720938321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G008082P03AtanP3 : Rat := ((21262116405375478061022544864390564795904019989246563402945953369 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G008082P03AtanP4 : Rat := ((58903620393215617963400496819476632257698060244071484363527814573068661096750686299041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G008082P03AtanP5 : Rat := ((163183966698200137728732749592244031751490960450999181774861805544213679601654450995884372388719891591153449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G008082P03AtanP6 : Rat := ((452077594035737040507111068246323506073346943141046751931200870500884492665719887074918427589984888886148074448482830452322450161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G008082P03AtanH6_exact : hsum (-q11EdgeS001G008082P03AtanDown ^ 2) 6 0 = q11EdgeS001G008082P03AtanH6 := by
  have hBridge1 : q11EdgeS001G008082P03AtanDown = N3.frac (52634166333) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52634166333 : Int) * (52634166333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2770355465569910666889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082P03AtanDown * q11EdgeS001G008082P03AtanDown) = N3.frac (2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P03AtanDown ^ 2) = (q11EdgeS001G008082P03AtanDown * q11EdgeS001G008082P03AtanDown) := pow_two q11EdgeS001G008082P03AtanDown
  have hBridge8 : (q11EdgeS001G008082P03AtanDown ^ 2) = N3.frac (2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P03AtanDown ^ 2)) = N3.frac (-2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G008082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G008082P03AtanH5_exact : hsum (-q11EdgeS001G008082P03AtanDown ^ 2) 5 1 = q11EdgeS001G008082P03AtanH5 := by
  have hBridge1 : q11EdgeS001G008082P03AtanDown = N3.frac (52634166333) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52634166333 : Int) * (52634166333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2770355465569910666889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082P03AtanDown * q11EdgeS001G008082P03AtanDown) = N3.frac (2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P03AtanDown ^ 2) = (q11EdgeS001G008082P03AtanDown * q11EdgeS001G008082P03AtanDown) := pow_two q11EdgeS001G008082P03AtanDown
  have hBridge8 : (q11EdgeS001G008082P03AtanDown ^ 2) = N3.frac (2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P03AtanDown ^ 2)) = N3.frac (-2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2770355465569910666889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P03AtanDown ^ 2)) * q11EdgeS001G008082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G008082P03AtanDown ^ 2)) * q11EdgeS001G008082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G008082P03AtanDown ^ 2)) * q11EdgeS001G008082P03AtanH6)) = q11EdgeS001G008082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P03AtanDown ^ 2) 5 0 q11EdgeS001G008082P03AtanH6 q11EdgeS001G008082P03AtanH5 q11EdgeS001G008082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1d872ed759334c90 : q11EdgeS001G008082P03AtanH4 = N3.frac (13273250816570791725765935) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G008082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P03AtanH4_exact : hsum (-q11EdgeS001G008082P03AtanDown ^ 2) 4 2 = q11EdgeS001G008082P03AtanH4 := by
  have hBridge1 : q11EdgeS001G008082P03AtanDown = N3.frac (52634166333) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52634166333 : Int) * (52634166333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2770355465569910666889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082P03AtanDown * q11EdgeS001G008082P03AtanDown) = N3.frac (2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P03AtanDown ^ 2) = (q11EdgeS001G008082P03AtanDown * q11EdgeS001G008082P03AtanDown) := pow_two q11EdgeS001G008082P03AtanDown
  have hBridge8 : (q11EdgeS001G008082P03AtanDown ^ 2) = N3.frac (2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P03AtanDown ^ 2)) = N3.frac (-2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P03AtanH4 = N3.frac (13273250816570791725765935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1d872ed759334c90
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2770355465569910666889 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2770355465569910666889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P03AtanDown ^ 2)) * q11EdgeS001G008082P03AtanH5) = N3.frac (-2770355465569910666889) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2770355465569910666889 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13273250816570791725765935 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G008082P03AtanDown ^ 2)) * q11EdgeS001G008082P03AtanH5)) = N3.frac (13273250816570791725765935) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13273250816570791725765935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13273250816570791725765935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G008082P03AtanDown ^ 2)) * q11EdgeS001G008082P03AtanH5)) = q11EdgeS001G008082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P03AtanDown ^ 2) 4 1 q11EdgeS001G008082P03AtanH5 q11EdgeS001G008082P03AtanH4 q11EdgeS001G008082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9a930aedff10e4b1 : q11EdgeS001G008082P03AtanH3 = N3.frac (16047917859460046521519359288608206178932904596791) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G008082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P03AtanH3_exact : hsum (-q11EdgeS001G008082P03AtanDown ^ 2) 3 3 = q11EdgeS001G008082P03AtanH3 := by
  have hBridge1 : q11EdgeS001G008082P03AtanDown = N3.frac (52634166333) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52634166333 : Int) * (52634166333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2770355465569910666889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082P03AtanDown * q11EdgeS001G008082P03AtanDown) = N3.frac (2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P03AtanDown ^ 2) = (q11EdgeS001G008082P03AtanDown * q11EdgeS001G008082P03AtanDown) := pow_two q11EdgeS001G008082P03AtanDown
  have hBridge8 : (q11EdgeS001G008082P03AtanDown ^ 2) = N3.frac (2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P03AtanDown ^ 2)) = N3.frac (-2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P03AtanH3 = N3.frac (16047917859460046521519359288608206178932904596791) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9a930aedff10e4b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P03AtanH4 = N3.frac (13273250816570791725765935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1d872ed759334c90
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2770355465569910666889 : Int) * (13273250816570791725765935 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-4085735882840796960167695895843862468907625135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P03AtanDown ^ 2)) * q11EdgeS001G008082P03AtanH4) = N3.frac (-4085735882840796960167695895843862468907625135) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-4085735882840796960167695895843862468907625135 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16047917859460046521519359288608206178932904596791 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G008082P03AtanDown ^ 2)) * q11EdgeS001G008082P03AtanH4)) = N3.frac (16047917859460046521519359288608206178932904596791) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16047917859460046521519359288608206178932904596791 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16047917859460046521519359288608206178932904596791 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G008082P03AtanDown ^ 2)) * q11EdgeS001G008082P03AtanH4)) = q11EdgeS001G008082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P03AtanDown ^ 2) 3 2 q11EdgeS001G008082P03AtanH4 q11EdgeS001G008082P03AtanH3 q11EdgeS001G008082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f8f60a165c159097 : q11EdgeS001G008082P03AtanH2 = N3.frac (19403561686167247538702336675601372017692788408830296231884841091033565251) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G008082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P03AtanH2_exact : hsum (-q11EdgeS001G008082P03AtanDown ^ 2) 2 4 = q11EdgeS001G008082P03AtanH2 := by
  have hBridge1 : q11EdgeS001G008082P03AtanDown = N3.frac (52634166333) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52634166333 : Int) * (52634166333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2770355465569910666889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082P03AtanDown * q11EdgeS001G008082P03AtanDown) = N3.frac (2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P03AtanDown ^ 2) = (q11EdgeS001G008082P03AtanDown * q11EdgeS001G008082P03AtanDown) := pow_two q11EdgeS001G008082P03AtanDown
  have hBridge8 : (q11EdgeS001G008082P03AtanDown ^ 2) = N3.frac (2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P03AtanDown ^ 2)) = N3.frac (-2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P03AtanH2 = N3.frac (19403561686167247538702336675601372017692788408830296231884841091033565251) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f8f60a165c159097
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P03AtanH3 = N3.frac (16047917859460046521519359288608206178932904596791) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9a930aedff10e4b1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2770355465569910666889 : Int) * (16047917859460046521519359288608206178932904596791 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-6351205278996017342787166514146331281906891360302461490565424637050457 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P03AtanDown ^ 2)) * q11EdgeS001G008082P03AtanH3) = N3.frac (-6351205278996017342787166514146331281906891360302461490565424637050457) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-6351205278996017342787166514146331281906891360302461490565424637050457 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19403561686167247538702336675601372017692788408830296231884841091033565251 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G008082P03AtanDown ^ 2)) * q11EdgeS001G008082P03AtanH3)) = N3.frac (19403561686167247538702336675601372017692788408830296231884841091033565251) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19403561686167247538702336675601372017692788408830296231884841091033565251 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19403561686167247538702336675601372017692788408830296231884841091033565251 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G008082P03AtanDown ^ 2)) * q11EdgeS001G008082P03AtanH3)) = q11EdgeS001G008082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P03AtanDown ^ 2) 2 3 q11EdgeS001G008082P03AtanH3 q11EdgeS001G008082P03AtanH2 q11EdgeS001G008082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8f0a67867bd81f63 : q11EdgeS001G008082P03AtanH1 = N3.frac (117318022686143665494015882110959285546159245106892247309168967870014657977245682222526472661489263) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G008082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P03AtanH1_exact : hsum (-q11EdgeS001G008082P03AtanDown ^ 2) 1 5 = q11EdgeS001G008082P03AtanH1 := by
  have hBridge1 : q11EdgeS001G008082P03AtanDown = N3.frac (52634166333) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52634166333 : Int) * (52634166333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2770355465569910666889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082P03AtanDown * q11EdgeS001G008082P03AtanDown) = N3.frac (2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P03AtanDown ^ 2) = (q11EdgeS001G008082P03AtanDown * q11EdgeS001G008082P03AtanDown) := pow_two q11EdgeS001G008082P03AtanDown
  have hBridge8 : (q11EdgeS001G008082P03AtanDown ^ 2) = N3.frac (2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P03AtanDown ^ 2)) = N3.frac (-2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P03AtanH1 = N3.frac (117318022686143665494015882110959285546159245106892247309168967870014657977245682222526472661489263) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8f0a67867bd81f63
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P03AtanH2 = N3.frac (19403561686167247538702336675601372017692788408830296231884841091033565251) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f8f60a165c159097
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-2770355465569910666889 : Int) * (19403561686167247538702336675601372017692788408830296231884841091033565251 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-53754763168796345903437242788693585663167874241218345972773520069142313563182676245480706674139 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P03AtanDown ^ 2)) * q11EdgeS001G008082P03AtanH2) = N3.frac (-53754763168796345903437242788693585663167874241218345972773520069142313563182676245480706674139) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-53754763168796345903437242788693585663167874241218345972773520069142313563182676245480706674139 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117318022686143665494015882110959285546159245106892247309168967870014657977245682222526472661489263 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G008082P03AtanDown ^ 2)) * q11EdgeS001G008082P03AtanH2)) = N3.frac (117318022686143665494015882110959285546159245106892247309168967870014657977245682222526472661489263) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117318022686143665494015882110959285546159245106892247309168967870014657977245682222526472661489263 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117318022686143665494015882110959285546159245106892247309168967870014657977245682222526472661489263 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G008082P03AtanDown ^ 2)) * q11EdgeS001G008082P03AtanH2)) = q11EdgeS001G008082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P03AtanDown ^ 2) 1 4 q11EdgeS001G008082P03AtanH2 q11EdgeS001G008082P03AtanH1 q11EdgeS001G008082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_21440aa7f91e7968 : q11EdgeS001G008082P03AtanH0 = N3.frac (141915405752993834805734341863050903314094514543619529192196081421235173571059414941634878800344992159466728302626364431411) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G008082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P03AtanH0_exact : hsum (-q11EdgeS001G008082P03AtanDown ^ 2) 0 6 = q11EdgeS001G008082P03AtanH0 := by
  have hBridge1 : q11EdgeS001G008082P03AtanDown = N3.frac (52634166333) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52634166333 : Int) * (52634166333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2770355465569910666889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082P03AtanDown * q11EdgeS001G008082P03AtanDown) = N3.frac (2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P03AtanDown ^ 2) = (q11EdgeS001G008082P03AtanDown * q11EdgeS001G008082P03AtanDown) := pow_two q11EdgeS001G008082P03AtanDown
  have hBridge8 : (q11EdgeS001G008082P03AtanDown ^ 2) = N3.frac (2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P03AtanDown ^ 2)) = N3.frac (-2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P03AtanH0 = N3.frac (141915405752993834805734341863050903314094514543619529192196081421235173571059414941634878800344992159466728302626364431411) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_21440aa7f91e7968
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P03AtanH1 = N3.frac (117318022686143665494015882110959285546159245106892247309168967870014657977245682222526472661489263) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8f0a67867bd81f63
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-2770355465569910666889 : Int) * (117318022686143665494015882110959285546159245106892247309168967870014657977245682222526472661489263 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-108337541786137625341212597114749774039304061987764013490183188500445639866850762995615630062588569507946155874747704269 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P03AtanDown ^ 2)) * q11EdgeS001G008082P03AtanH1) = N3.frac (-108337541786137625341212597114749774039304061987764013490183188500445639866850762995615630062588569507946155874747704269) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-108337541786137625341212597114749774039304061987764013490183188500445639866850762995615630062588569507946155874747704269 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141915405752993834805734341863050903314094514543619529192196081421235173571059414941634878800344992159466728302626364431411 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G008082P03AtanDown ^ 2)) * q11EdgeS001G008082P03AtanH1)) = N3.frac (141915405752993834805734341863050903314094514543619529192196081421235173571059414941634878800344992159466728302626364431411) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141915405752993834805734341863050903314094514543619529192196081421235173571059414941634878800344992159466728302626364431411 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141915405752993834805734341863050903314094514543619529192196081421235173571059414941634878800344992159466728302626364431411 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G008082P03AtanDown ^ 2)) * q11EdgeS001G008082P03AtanH1)) = q11EdgeS001G008082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P03AtanDown ^ 2) 0 5 q11EdgeS001G008082P03AtanH1 q11EdgeS001G008082P03AtanH0 q11EdgeS001G008082P03AtanH1_exact hBridge33
theorem q11EdgeS001G008082P03AtanP0_exact : (q11EdgeS001G008082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G008082P03AtanP0 := by
  have hBridge1 : q11EdgeS001G008082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G008082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0cc3f79f6fc893f9 : q11EdgeS001G008082P03AtanP1 = N3.frac (2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G008082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P03AtanP1_exact : (q11EdgeS001G008082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G008082P03AtanP1 := by
  have hBridge1 : q11EdgeS001G008082P03AtanP1 = N3.frac (2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0cc3f79f6fc893f9
  have hBridge2 : q11EdgeS001G008082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G008082P03AtanDown = N3.frac (52634166333) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52634166333 : Int) * (52634166333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2770355465569910666889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082P03AtanDown * q11EdgeS001G008082P03AtanDown) = N3.frac (2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P03AtanDown ^ 2) = (q11EdgeS001G008082P03AtanDown * q11EdgeS001G008082P03AtanDown) := pow_two q11EdgeS001G008082P03AtanDown
  have hBridge10 : (q11EdgeS001G008082P03AtanDown ^ 2) = N3.frac (2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2770355465569910666889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2770355465569910666889 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P03AtanP0 * (q11EdgeS001G008082P03AtanDown ^ 2)) = N3.frac (2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2770355465569910666889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2770355465569910666889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P03AtanP0 * (q11EdgeS001G008082P03AtanDown ^ 2)) = q11EdgeS001G008082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P03AtanDown ^ 2) 0 q11EdgeS001G008082P03AtanP0 q11EdgeS001G008082P03AtanP1 q11EdgeS001G008082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_91a5deb9a388a2f3 : q11EdgeS001G008082P03AtanP2 = N3.frac (7674869405613076486480269565003864720938321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G008082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P03AtanP2_exact : (q11EdgeS001G008082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G008082P03AtanP2 := by
  have hBridge1 : q11EdgeS001G008082P03AtanP2 = N3.frac (7674869405613076486480269565003864720938321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_91a5deb9a388a2f3
  have hBridge2 : q11EdgeS001G008082P03AtanP1 = N3.frac (2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0cc3f79f6fc893f9
  have hBridge3 : q11EdgeS001G008082P03AtanDown = N3.frac (52634166333) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52634166333 : Int) * (52634166333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2770355465569910666889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082P03AtanDown * q11EdgeS001G008082P03AtanDown) = N3.frac (2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P03AtanDown ^ 2) = (q11EdgeS001G008082P03AtanDown * q11EdgeS001G008082P03AtanDown) := pow_two q11EdgeS001G008082P03AtanDown
  have hBridge10 : (q11EdgeS001G008082P03AtanDown ^ 2) = N3.frac (2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2770355465569910666889 : Int) * (2770355465569910666889 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (7674869405613076486480269565003864720938321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P03AtanP1 * (q11EdgeS001G008082P03AtanDown ^ 2)) = N3.frac (7674869405613076486480269565003864720938321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7674869405613076486480269565003864720938321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (7674869405613076486480269565003864720938321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P03AtanP1 * (q11EdgeS001G008082P03AtanDown ^ 2)) = q11EdgeS001G008082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P03AtanDown ^ 2) 1 q11EdgeS001G008082P03AtanP1 q11EdgeS001G008082P03AtanP2 q11EdgeS001G008082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0280cc096e65db8a : q11EdgeS001G008082P03AtanP3 = N3.frac (21262116405375478061022544864390564795904019989246563402945953369) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G008082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P03AtanP3_exact : (q11EdgeS001G008082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G008082P03AtanP3 := by
  have hBridge1 : q11EdgeS001G008082P03AtanP3 = N3.frac (21262116405375478061022544864390564795904019989246563402945953369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0280cc096e65db8a
  have hBridge2 : q11EdgeS001G008082P03AtanP2 = N3.frac (7674869405613076486480269565003864720938321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_91a5deb9a388a2f3
  have hBridge3 : q11EdgeS001G008082P03AtanDown = N3.frac (52634166333) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52634166333 : Int) * (52634166333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2770355465569910666889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082P03AtanDown * q11EdgeS001G008082P03AtanDown) = N3.frac (2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P03AtanDown ^ 2) = (q11EdgeS001G008082P03AtanDown * q11EdgeS001G008082P03AtanDown) := pow_two q11EdgeS001G008082P03AtanDown
  have hBridge10 : (q11EdgeS001G008082P03AtanDown ^ 2) = N3.frac (2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7674869405613076486480269565003864720938321 : Int) * (2770355465569910666889 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (21262116405375478061022544864390564795904019989246563402945953369 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P03AtanP2 * (q11EdgeS001G008082P03AtanDown ^ 2)) = N3.frac (21262116405375478061022544864390564795904019989246563402945953369) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21262116405375478061022544864390564795904019989246563402945953369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (21262116405375478061022544864390564795904019989246563402945953369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P03AtanP2 * (q11EdgeS001G008082P03AtanDown ^ 2)) = q11EdgeS001G008082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P03AtanDown ^ 2) 2 q11EdgeS001G008082P03AtanP2 q11EdgeS001G008082P03AtanP3 q11EdgeS001G008082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5550239b5099aec0 : q11EdgeS001G008082P03AtanP4 = N3.frac (58903620393215617963400496819476632257698060244071484363527814573068661096750686299041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G008082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P03AtanP4_exact : (q11EdgeS001G008082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G008082P03AtanP4 := by
  have hBridge1 : q11EdgeS001G008082P03AtanP4 = N3.frac (58903620393215617963400496819476632257698060244071484363527814573068661096750686299041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5550239b5099aec0
  have hBridge2 : q11EdgeS001G008082P03AtanP3 = N3.frac (21262116405375478061022544864390564795904019989246563402945953369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0280cc096e65db8a
  have hBridge3 : q11EdgeS001G008082P03AtanDown = N3.frac (52634166333) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52634166333 : Int) * (52634166333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2770355465569910666889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082P03AtanDown * q11EdgeS001G008082P03AtanDown) = N3.frac (2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P03AtanDown ^ 2) = (q11EdgeS001G008082P03AtanDown * q11EdgeS001G008082P03AtanDown) := pow_two q11EdgeS001G008082P03AtanDown
  have hBridge10 : (q11EdgeS001G008082P03AtanDown ^ 2) = N3.frac (2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21262116405375478061022544864390564795904019989246563402945953369 : Int) * (2770355465569910666889 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (58903620393215617963400496819476632257698060244071484363527814573068661096750686299041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P03AtanP3 * (q11EdgeS001G008082P03AtanDown ^ 2)) = N3.frac (58903620393215617963400496819476632257698060244071484363527814573068661096750686299041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58903620393215617963400496819476632257698060244071484363527814573068661096750686299041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (58903620393215617963400496819476632257698060244071484363527814573068661096750686299041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P03AtanP3 * (q11EdgeS001G008082P03AtanDown ^ 2)) = q11EdgeS001G008082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P03AtanDown ^ 2) 3 q11EdgeS001G008082P03AtanP3 q11EdgeS001G008082P03AtanP4 q11EdgeS001G008082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0dab5d73bac5a2aa : q11EdgeS001G008082P03AtanP5 = N3.frac (163183966698200137728732749592244031751490960450999181774861805544213679601654450995884372388719891591153449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G008082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P03AtanP5_exact : (q11EdgeS001G008082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G008082P03AtanP5 := by
  have hBridge1 : q11EdgeS001G008082P03AtanP5 = N3.frac (163183966698200137728732749592244031751490960450999181774861805544213679601654450995884372388719891591153449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0dab5d73bac5a2aa
  have hBridge2 : q11EdgeS001G008082P03AtanP4 = N3.frac (58903620393215617963400496819476632257698060244071484363527814573068661096750686299041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5550239b5099aec0
  have hBridge3 : q11EdgeS001G008082P03AtanDown = N3.frac (52634166333) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52634166333 : Int) * (52634166333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2770355465569910666889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082P03AtanDown * q11EdgeS001G008082P03AtanDown) = N3.frac (2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P03AtanDown ^ 2) = (q11EdgeS001G008082P03AtanDown * q11EdgeS001G008082P03AtanDown) := pow_two q11EdgeS001G008082P03AtanDown
  have hBridge10 : (q11EdgeS001G008082P03AtanDown ^ 2) = N3.frac (2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58903620393215617963400496819476632257698060244071484363527814573068661096750686299041 : Int) * (2770355465569910666889 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (163183966698200137728732749592244031751490960450999181774861805544213679601654450995884372388719891591153449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P03AtanP4 * (q11EdgeS001G008082P03AtanDown ^ 2)) = N3.frac (163183966698200137728732749592244031751490960450999181774861805544213679601654450995884372388719891591153449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (163183966698200137728732749592244031751490960450999181774861805544213679601654450995884372388719891591153449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (163183966698200137728732749592244031751490960450999181774861805544213679601654450995884372388719891591153449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P03AtanP4 * (q11EdgeS001G008082P03AtanDown ^ 2)) = q11EdgeS001G008082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P03AtanDown ^ 2) 4 q11EdgeS001G008082P03AtanP4 q11EdgeS001G008082P03AtanP5 q11EdgeS001G008082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ec3d7032950691ed : q11EdgeS001G008082P03AtanP6 = N3.frac (452077594035737040507111068246323506073346943141046751931200870500884492665719887074918427589984888886148074448482830452322450161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G008082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P03AtanP6_exact : (q11EdgeS001G008082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G008082P03AtanP6 := by
  have hBridge1 : q11EdgeS001G008082P03AtanP6 = N3.frac (452077594035737040507111068246323506073346943141046751931200870500884492665719887074918427589984888886148074448482830452322450161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ec3d7032950691ed
  have hBridge2 : q11EdgeS001G008082P03AtanP5 = N3.frac (163183966698200137728732749592244031751490960450999181774861805544213679601654450995884372388719891591153449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0dab5d73bac5a2aa
  have hBridge3 : q11EdgeS001G008082P03AtanDown = N3.frac (52634166333) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52634166333 : Int) * (52634166333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2770355465569910666889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082P03AtanDown * q11EdgeS001G008082P03AtanDown) = N3.frac (2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P03AtanDown ^ 2) = (q11EdgeS001G008082P03AtanDown * q11EdgeS001G008082P03AtanDown) := pow_two q11EdgeS001G008082P03AtanDown
  have hBridge10 : (q11EdgeS001G008082P03AtanDown ^ 2) = N3.frac (2770355465569910666889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (163183966698200137728732749592244031751490960450999181774861805544213679601654450995884372388719891591153449 : Int) * (2770355465569910666889 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (452077594035737040507111068246323506073346943141046751931200870500884492665719887074918427589984888886148074448482830452322450161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P03AtanP5 * (q11EdgeS001G008082P03AtanDown ^ 2)) = N3.frac (452077594035737040507111068246323506073346943141046751931200870500884492665719887074918427589984888886148074448482830452322450161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (452077594035737040507111068246323506073346943141046751931200870500884492665719887074918427589984888886148074448482830452322450161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (452077594035737040507111068246323506073346943141046751931200870500884492665719887074918427589984888886148074448482830452322450161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P03AtanP5 * (q11EdgeS001G008082P03AtanDown ^ 2)) = q11EdgeS001G008082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P03AtanDown ^ 2) 5 q11EdgeS001G008082P03AtanP5 q11EdgeS001G008082P03AtanP6 q11EdgeS001G008082P03AtanP5_exact hBridge19
def q11EdgeS001G008082P03AtanSeries : QI := ⟨((117392485338034155573441552709686170414823816630694063844039515292536794204427247826872787903522965077978758444391646263800443998463511845918648055540252839829 : Rat) / (715 * 2 ^ 520)), ((117392485340266208404337487944061547427174620431357975299195627028725395726943103561703135486569085325264823723359828844456743254636136275968860651193679573099 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS001G008082P03AtanShifted : QI := ⟨((117392485338034155573441552709686170414823816630694063844039515292536794204427247826872787903522965077978758444391646263800443998463511845918648055540252839829 : Rat) / (715 * 2 ^ 520)), ((117392485340266208404337487944061547427174620431357975299195627028725395726943103561703135486569085325264823723359828844456743254636136275968860651193679573099 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS001G008082P03AtanPositive : QI := ⟨((71289084221426697128223265929101006352203722858683051996318292740994699302511778839495800674226463686998534581140057653409634021957931467495253495424446113101036263096687489 : Rat) / (13637542724609375 * 2 ^ 520)), ((71289084221469270157611059680853074716878881387564542738639788318524506582896003906026495750660969730250623902975585695204949123825319171653875629617922222302180978893546623 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS001G008082P03AtanValue : QI := ⟨((1674514809865 : Rat) / 1099511627776), ((1674514809867 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b720030be4e32ce7 : q11EdgeS001G008082P03AtanSeries.lo = N3.frac (117392485338034155573441552709686170414823816630694063844039515292536794204427247826872787903522965077978758444391646263800443998463511845918648055540252839829) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fe510b34fece428c : q11EdgeS001G008082P03AtanSeries.hi = N3.frac (117392485340266208404337487944061547427174620431357975299195627028725395726943103561703135486569085325264823723359828844456743254636136275968860651193679573099) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P03AtanSeries_exact : atser q11EdgeS001G008082P03AtanRatio = q11EdgeS001G008082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G008082P03AtanRatio q11EdgeS001G008082P03AtanDown q11EdgeS001G008082P03AtanUp q11EdgeS001G008082P03AtanH0 q11EdgeS001G008082P03AtanP6 q11EdgeS001G008082P03AtanSeries
    q11EdgeS001G008082P03AtanDown_exact q11EdgeS001G008082P03AtanUp_exact q11EdgeS001G008082P03AtanH0_exact q11EdgeS001G008082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P03AtanDown = N3.frac (52634166333) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G008082P03AtanUp = N3.frac (26317083167) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G008082P03AtanH0 = N3.frac (141915405752993834805734341863050903314094514543619529192196081421235173571059414941634878800344992159466728302626364431411) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_21440aa7f91e7968
  have hBridge7 : q11EdgeS001G008082P03AtanP6 = N3.frac (452077594035737040507111068246323506073346943141046751931200870500884492665719887074918427589984888886148074448482830452322450161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ec3d7032950691ed
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (52634166333 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52634166333 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G008082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (52634166333 : Int) * (141915405752993834805734341863050903314094514543619529192196081421235173571059414941634878800344992159466728302626364431411 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (7469599071618262613888546091830106351879951621771757883369197675076103164049266841063675697731653815104952638059754826233961543885863 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G008082P03AtanDown * q11EdgeS001G008082P03AtanH0) = N3.frac (7469599071618262613888546091830106351879951621771757883369197675076103164049266841063675697731653815104952638059754826233961543885863) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (52634166333 : Int) * (452077594035737040507111068246323506073346943141046751931200870500884492665719887074918427589984888886148074448482830452322450161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (23794727279899432136300442635382306034392278703302948220876215590377947410587819103487233350178080966590040850189112537522177467924176629613 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G008082P03AtanDown * q11EdgeS001G008082P03AtanP6) = N3.frac (23794727279899432136300442635382306034392278703302948220876215590377947410587819103487233350178080966590040850189112537522177467924176629613) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (23794727279899432136300442635382306034392278703302948220876215590377947410587819103487233350178080966590040850189112537522177467924176629613 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (23794727279899432136300442635382306034392278703302948220876215590377947410587819103487233350178080966590040850189112537522177467924176629613 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G008082P03AtanDown * q11EdgeS001G008082P03AtanP6) / (13 : Rat)) = N3.frac (23794727279899432136300442635382306034392278703302948220876215590377947410587819103487233350178080966590040850189112537522177467924176629613) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((7469599071618262613888546091830106351879951621771757883369197675076103164049266841063675697731653815104952638059754826233961543885863 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (23794727279899432136300442635382306034392278703302948220876215590377947410587819103487233350178080966590040850189112537522177467924176629613 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (117392485338034155573441552709686170414823816630694063844039515292536794204427247826872787903522965077978758444391646263800443998463511845918648055540252839829 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G008082P03AtanDown * q11EdgeS001G008082P03AtanH0) - ((q11EdgeS001G008082P03AtanDown * q11EdgeS001G008082P03AtanP6) / (13 : Rat))) = N3.frac (117392485338034155573441552709686170414823816630694063844039515292536794204427247826872787903522965077978758444391646263800443998463511845918648055540252839829) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((7469599071618262613888546091830106351879951621771757883369197675076103164049266841063675697731653815104952638059754826233961543885863 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (23794727279899432136300442635382306034392278703302948220876215590377947410587819103487233350178080966590040850189112537522177467924176629613 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (117392485338034158190861553498623705407872506522747727627190172655861098500810962768447003068183066461574426963980552588704937519265890973358169527199682097259 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G008082P03AtanDown * q11EdgeS001G008082P03AtanH0) + ((q11EdgeS001G008082P03AtanDown * q11EdgeS001G008082P03AtanP6) / (13 : Rat))) = N3.frac (117392485338034158190861553498623705407872506522747727627190172655861098500810962768447003068183066461574426963980552588704937519265890973358169527199682097259) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((26317083167 : Int) * 1099511627776 - (52634166333 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G008082P03AtanUp - q11EdgeS001G008082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((117392485338034158190861553498623705407872506522747727627190172655861098500810962768447003068183066461574426963980552588704937519265890973358169527199682097259 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (117392485340266208404337487944061547427174620431357975299195627028725395726943103561703135486569085325264823723359828844456743254636136275968860651193679573099 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G008082P03AtanDown * q11EdgeS001G008082P03AtanH0) + ((q11EdgeS001G008082P03AtanDown * q11EdgeS001G008082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G008082P03AtanUp - q11EdgeS001G008082P03AtanDown)) = N3.frac (117392485340266208404337487944061547427174620431357975299195627028725395726943103561703135486569085325264823723359828844456743254636136275968860651193679573099) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G008082P03AtanSeries.lo = N3.frac (117392485338034155573441552709686170414823816630694063844039515292536794204427247826872787903522965077978758444391646263800443998463511845918648055540252839829) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b720030be4e32ce7
  have hBridge52 : q11EdgeS001G008082P03AtanSeries.hi = N3.frac (117392485340266208404337487944061547427174620431357975299195627028725395726943103561703135486569085325264823723359828844456743254636136275968860651193679573099) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe510b34fece428c
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (117392485338034155573441552709686170414823816630694063844039515292536794204427247826872787903522965077978758444391646263800443998463511845918648055540252839829 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (117392485338034155573441552709686170414823816630694063844039515292536794204427247826872787903522965077978758444391646263800443998463511845918648055540252839829 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G008082P03AtanDown * q11EdgeS001G008082P03AtanH0) - ((q11EdgeS001G008082P03AtanDown * q11EdgeS001G008082P03AtanP6) / (13 : Rat))) = q11EdgeS001G008082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (117392485340266208404337487944061547427174620431357975299195627028725395726943103561703135486569085325264823723359828844456743254636136275968860651193679573099 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (117392485340266208404337487944061547427174620431357975299195627028725395726943103561703135486569085325264823723359828844456743254636136275968860651193679573099 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G008082P03AtanDown * q11EdgeS001G008082P03AtanH0) + ((q11EdgeS001G008082P03AtanDown * q11EdgeS001G008082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G008082P03AtanUp - q11EdgeS001G008082P03AtanDown)) = q11EdgeS001G008082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2c6b6e55b0add92d : q11EdgeS001G008082P03AtanShifted.lo = N3.frac (117392485338034155573441552709686170414823816630694063844039515292536794204427247826872787903522965077978758444391646263800443998463511845918648055540252839829) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b3b164f4650f2831 : q11EdgeS001G008082P03AtanShifted.hi = N3.frac (117392485340266208404337487944061547427174620431357975299195627028725395726943103561703135486569085325264823723359828844456743254636136275968860651193679573099) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P03AtanShifted_exact : atanS q11EdgeS001G008082P03AtanReduced = q11EdgeS001G008082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G008082P03AtanReduced q11EdgeS001G008082P03AtanRatio q11EdgeS001G008082P03AtanIndex q11EdgeS001G008082P03AtanSeries q11EdgeS001G008082P03AtanShifted
    q11EdgeS001G008082P03AtanIndex_exact q11EdgeS001G008082P03AtanRatio_exact q11EdgeS001G008082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P03AtanSeries.lo = N3.frac (117392485338034155573441552709686170414823816630694063844039515292536794204427247826872787903522965077978758444391646263800443998463511845918648055540252839829) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b720030be4e32ce7
  have hBridge5 : q11EdgeS001G008082P03AtanSeries.hi = N3.frac (117392485340266208404337487944061547427174620431357975299195627028725395726943103561703135486569085325264823723359828844456743254636136275968860651193679573099) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe510b34fece428c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (117392485338034155573441552709686170414823816630694063844039515292536794204427247826872787903522965077978758444391646263800443998463511845918648055540252839829 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (117392485338034155573441552709686170414823816630694063844039515292536794204427247826872787903522965077978758444391646263800443998463511845918648055540252839829 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G008082P03AtanSeries.lo) = N3.frac (117392485338034155573441552709686170414823816630694063844039515292536794204427247826872787903522965077978758444391646263800443998463511845918648055540252839829) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (117392485340266208404337487944061547427174620431357975299195627028725395726943103561703135486569085325264823723359828844456743254636136275968860651193679573099 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (117392485340266208404337487944061547427174620431357975299195627028725395726943103561703135486569085325264823723359828844456743254636136275968860651193679573099 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G008082P03AtanSeries.hi) = N3.frac (117392485340266208404337487944061547427174620431357975299195627028725395726943103561703135486569085325264823723359828844456743254636136275968860651193679573099) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G008082P03AtanShifted.lo = N3.frac (117392485338034155573441552709686170414823816630694063844039515292536794204427247826872787903522965077978758444391646263800443998463511845918648055540252839829) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c6b6e55b0add92d
  have hBridge17 : q11EdgeS001G008082P03AtanShifted.hi = N3.frac (117392485340266208404337487944061547427174620431357975299195627028725395726943103561703135486569085325264823723359828844456743254636136275968860651193679573099) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3b164f4650f2831
  have hInt18 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (117392485338034155573441552709686170414823816630694063844039515292536794204427247826872787903522965077978758444391646263800443998463511845918648055540252839829 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (117392485338034155573441552709686170414823816630694063844039515292536794204427247826872787903522965077978758444391646263800443998463511845918648055540252839829 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G008082P03AtanSeries.lo) = q11EdgeS001G008082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (117392485340266208404337487944061547427174620431357975299195627028725395726943103561703135486569085325264823723359828844456743254636136275968860651193679573099 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (117392485340266208404337487944061547427174620431357975299195627028725395726943103561703135486569085325264823723359828844456743254636136275968860651193679573099 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G008082P03AtanSeries.hi) = q11EdgeS001G008082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G008082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_01da6436781d942e : q11EdgeS001G008082P03AtanPositive.lo = N3.frac (71289084221426697128223265929101006352203722858683051996318292740994699302511778839495800674226463686998534581140057653409634021957931467495253495424446113101036263096687489) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8658cbd5ee1b9bf9 : q11EdgeS001G008082P03AtanPositive.hi = N3.frac (71289084221469270157611059680853074716878881387564542738639788318524506582896003906026495750660969730250623902975585695204949123825319171653875629617922222302180978893546623) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P03AtanPositive_exact : atanP q11EdgeS001G008082P03AtanMagnitude = q11EdgeS001G008082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G008082P03AtanMagnitude q11EdgeS001G008082P03AtanReduced q11EdgeS001G008082P03AtanShifted q11EdgeS001G008082P03AtanPositive
    q11EdgeS001G008082P03AtanReduced_exact q11EdgeS001G008082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P03AtanMagnitude = N3.frac (556351972681281411231) (26632844556250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26632844556250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26632844556249999999 rfl
  have hInt7 : (1 : Int) * 26632844556250000000 < (556351972681281411231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 529719128125031411230 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G008082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G008082P03AtanShifted.lo = N3.frac (117392485338034155573441552709686170414823816630694063844039515292536794204427247826872787903522965077978758444391646263800443998463511845918648055540252839829) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c6b6e55b0add92d
  have hBridge24 : q11EdgeS001G008082P03AtanShifted.hi = N3.frac (117392485340266208404337487944061547427174620431357975299195627028725395726943103561703135486569085325264823723359828844456743254636136275968860651193679573099) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3b164f4650f2831
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (117392485340266208404337487944061547427174620431357975299195627028725395726943103561703135486569085325264823723359828844456743254636136275968860651193679573099 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (71289084221426697128223265929101006352203722858683051996318292740994699302511778839495800674226463686998534581140057653409634021957931467495253495424446113101036263096687489 : Int) * 100000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G008082P03AtanShifted.hi) = N3.frac (71289084221426697128223265929101006352203722858683051996318292740994699302511778839495800674226463686998534581140057653409634021957931467495253495424446113101036263096687489) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (117392485338034155573441552709686170414823816630694063844039515292536794204427247826872787903522965077978758444391646263800443998463511845918648055540252839829 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (71289084221469270157611059680853074716878881387564542738639788318524506582896003906026495750660969730250623902975585695204949123825319171653875629617922222302180978893546623 : Int) * 200000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G008082P03AtanShifted.lo) = N3.frac (71289084221469270157611059680853074716878881387564542738639788318524506582896003906026495750660969730250623902975585695204949123825319171653875629617922222302180978893546623) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G008082P03AtanPositive.lo = N3.frac (71289084221426697128223265929101006352203722858683051996318292740994699302511778839495800674226463686998534581140057653409634021957931467495253495424446113101036263096687489) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01da6436781d942e
  have hBridge46 : q11EdgeS001G008082P03AtanPositive.hi = N3.frac (71289084221469270157611059680853074716878881387564542738639788318524506582896003906026495750660969730250623902975585695204949123825319171653875629617922222302180978893546623) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8658cbd5ee1b9bf9
  have hInt47 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (71289084221426697128223265929101006352203722858683051996318292740994699302511778839495800674226463686998534581140057653409634021957931467495253495424446113101036263096687489 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (71289084221426697128223265929101006352203722858683051996318292740994699302511778839495800674226463686998534581140057653409634021957931467495253495424446113101036263096687489 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G008082P03AtanShifted.hi) = q11EdgeS001G008082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (71289084221469270157611059680853074716878881387564542738639788318524506582896003906026495750660969730250623902975585695204949123825319171653875629617922222302180978893546623 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (71289084221469270157611059680853074716878881387564542738639788318524506582896003906026495750660969730250623902975585695204949123825319171653875629617922222302180978893546623 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G008082P03AtanShifted.lo) = q11EdgeS001G008082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G008082P03AtanValue_exact : atanI q11EdgeS001G008082P03AtanArgument = q11EdgeS001G008082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G008082P03AtanArgument q11EdgeS001G008082P03AtanMagnitude q11EdgeS001G008082P03AtanPositive q11EdgeS001G008082P03AtanValue
    q11EdgeS001G008082P03AtanMagnitude_exact q11EdgeS001G008082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P03AtanArgument = N3.frac (556351972681281411231) (26632844556250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26632844556250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26632844556249999999 rfl
  have hInt7 : (0 : Int) * 26632844556250000000 ≤ (556351972681281411231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556351972681281411231 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G008082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G008082P03AtanPositive.lo = N3.frac (71289084221426697128223265929101006352203722858683051996318292740994699302511778839495800674226463686998534581140057653409634021957931467495253495424446113101036263096687489) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01da6436781d942e
  have hBridge10 : q11EdgeS001G008082P03AtanPositive.hi = N3.frac (71289084221469270157611059680853074716878881387564542738639788318524506582896003906026495750660969730250623902975585695204949123825319171653875629617922222302180978893546623) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8658cbd5ee1b9bf9
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1674514809865 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) ≤ (71289084221426697128223265929101006352203722858683051996318292740994699302511778839495800674226463686998534581140057653409634021957931467495253495424446113101036263096687489 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11513149325620682236916613394887934152271390777666885817293676359486267221195917771278124989972952407222750652089277997429014385673084409514173932798948789843059503964094464 rfl
  have hInt13 : (71289084221426697128223265929101006352203722858683051996318292740994699302511778839495800674226463686998534581140057653409634021957931467495253495424446113101036263096687489 : Int) * 1099511627776 < ((1674514809865 : Int)+1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 35296336367294146504271999269746733724426590480748940672317390204288446067390928363552637330287477040034928930934831018002792382933076711148424011729128010156940496035905535 rfl
  have hBridge14 : (rdn q11EdgeS001G008082P03AtanPositive.lo) = N3.frac (1674514809865) 1099511627776 := root129_rdn_cert (1674514809865 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1674514809867 : Int)-1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) < (71289084221469270157611059680853074716878881387564542738639788318524506582896003906026495750660969730250623902975585695204949123825319171653875629617922222302180978893546623 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11513204474234446230006740349071197836910804206633234892266221810546491546115512195659840540326313924294448451925838047043919505401070561223601735788629458188546876477800447 rfl
  have hInt17 : (71289084221469270157611059680853074716878881387564542738639788318524506582896003906026495750660969730250623902975585695204949123825319171653875629617922222302180978893546623 : Int) * 1099511627776 ≤ (1674514809867 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 35296281218680382511181872315563470039787177051782591597344844753228221742471333939170921779934115522963231131098270968387887263205090559438996208739447341811453123522199552 rfl
  have hBridge18 : (rup q11EdgeS001G008082P03AtanPositive.hi) = N3.frac (1674514809867) 1099511627776 := root129_rup_cert (1674514809867 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G008082P03AtanValue.lo = N3.frac (1674514809865) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G008082P03AtanValue.hi = N3.frac (1674514809867) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1674514809865 : Int) * 1099511627776 = (1674514809865 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G008082P03AtanPositive.lo) = q11EdgeS001G008082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1674514809867 : Int) * 1099511627776 = (1674514809867 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G008082P03AtanPositive.hi) = q11EdgeS001G008082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G008082P03 : EV := ⟨⟨((-342612665167 : Rat) / 549755813888), ((-85653166291 : Rat) / 137438953472)⟩, ⟨((1267862389917 : Rat) / 2199023255552), ((1267862389923 : Rat) / 2199023255552)⟩, ⟨((1674514809865 : Rat) / 1099511627776), ((1674514809867 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G008082P03AtU_exact : edge q11EdgeS001G008082P03U q11EdgeS001G008082Y = q11EdgeS001G008082P03 := by
  refine q11Edge082_exact q11EdgeS001G008082P03U q11EdgeS001G008082Y q11EdgeS001G008082P03LogArgument q11EdgeS001G008082P03AtanArgument q11EdgeS001G008082P03LogValue q11EdgeS001G008082P03AtanValue q11EdgeS001G008082P03
    q11EdgeS001G008082P03LogArgument_exact q11EdgeS001G008082P03AtanArgument_exact q11EdgeS001G008082P03LogValue_exact q11EdgeS001G008082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P03U = N3.frac (556351972681281411231) (312932826778532751250) := rfl
  have hBridge5 : q11EdgeS001G008082Y = N3.frac (21306275645000000) (250346261422826201) := rfl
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
  have hInt17 : 0 < (312932826778532751250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312932826778532751249 rfl
  have hInt18 : (0 : Int) * 312932826778532751250 ≤ (556351972681281411231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556351972681281411231 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G008082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250346261422826201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250346261422826200 rfl
  have hInt22 : (0 : Int) * 250346261422826201 ≤ (21306275645000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21306275645000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G008082P03LogValue.lo = N3.frac (1267862389917) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G008082P03LogValue.hi = N3.frac (1267862389923) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1267862389917 : Int) * (2199023255552 : Int) = (1267862389917 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P03LogValue.lo) = N3.frac (1267862389917) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1267862389923 : Int) * (2199023255552 : Int) = (1267862389923 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P03LogValue.hi) = N3.frac (1267862389923) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G008082P03AtanValue.lo = N3.frac (1674514809865) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G008082P03AtanValue.hi = N3.frac (1674514809867) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1267862389917 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-931160865635 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P03LogValue.lo) - (1 : Rat)) = N3.frac (-931160865635) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312932826778532751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (137629312702323835031926079488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (556351972681281411231 : Int) * (-931160865635 : Int) * (137629312702323835031926079488000 : Int) = (-103610636895928374168578474189337 : Int) * 312932826778532751250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P03LogValue.lo) - (1 : Rat))) = N3.frac (-103610636895928374168578474189337) (137629312702323835031926079488000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4300916021947619844747689984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (21306275645000000 : Int) * (1674514809865 : Int) * (4300916021947619844747689984 : Int) = (557463657978413363092578125 : Int) * 250346261422826201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G008082Y * q11EdgeS001G008082P03AtanValue.lo) = N3.frac (557463657978413363092578125) (4300916021947619844747689984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (137629312702323835031926079488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4300916021947619844747689984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (137629312702323835031926079488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-103610636895928374168578474189337 : Int) * 4300916021947619844747689984 + (557463657978413363092578125 : Int) * 137629312702323835031926079488000) * (137629312702323835031926079488000 : Int) = (-85771799840619146549615974189337 : Int) * 137629312702323835031926079488000 * 4300916021947619844747689984 := rfl
  have hBridge57 : ((q11EdgeS001G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P03AtanValue.lo)) = N3.frac (-85771799840619146549615974189337) (137629312702323835031926079488000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1267862389923 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-931160865629 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P03LogValue.hi) - (1 : Rat)) = N3.frac (-931160865629) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312932826778532751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (688146563511619175159630397440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (556351972681281411231 : Int) * (-931160865629 : Int) * (688146563511619175159630397440000 : Int) = (-518053184476303759006804682479299 : Int) * 312932826778532751250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P03LogValue.hi) - (1 : Rat))) = N3.frac (-518053184476303759006804682479299) (688146563511619175159630397440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4300916021947619844747689984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (21306275645000000 : Int) * (1674514809867 : Int) * (4300916021947619844747689984 : Int) = (557463657979079184206484375 : Int) * 250346261422826201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G008082Y * q11EdgeS001G008082P03AtanValue.hi) = N3.frac (557463657979079184206484375) (4300916021947619844747689984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (688146563511619175159630397440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4300916021947619844747689984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (688146563511619175159630397440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-518053184476303759006804682479299 : Int) * 4300916021947619844747689984 + (557463657979079184206484375 : Int) * 688146563511619175159630397440000) * (688146563511619175159630397440000 : Int) = (-428858999199651089533767182479299 : Int) * 688146563511619175159630397440000 * 4300916021947619844747689984 := rfl
  have hBridge77 : ((q11EdgeS001G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P03AtanValue.hi)) = N3.frac (-428858999199651089533767182479299) (688146563511619175159630397440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (137629312702323835031926079488000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-685225330334 : Int) * 137629312702323835031926079488000 ≤ (-85771799840619146549615974189337 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54816882753115524824414696767488 rfl
  have hInt80 : (-85771799840619146549615974189337 : Int) * 1099511627776 < ((-685225330334 : Int)+1) * 137629312702323835031926079488000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82812429949208310207511382720511 rfl
  have hBridge81 : (rdn ((q11EdgeS001G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P03AtanValue.lo))) = N3.frac (-685225330334) 1099511627776 := root129_rdn_cert (-685225330334 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (688146563511619175159630397440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-685225330328 : Int)-1) * 688146563511619175159630397440000 < (-428858999199651089533767182479299 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 620776863883978666150285044350975 rfl
  have hInt84 : (-428858999199651089533767182479299 : Int) * 1099511627776 ≤ (-685225330328 : Int) * 688146563511619175159630397440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67369699627640509009345353089024 rfl
  have hBridge85 : (rup ((q11EdgeS001G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P03AtanValue.hi))) = N3.frac (-685225330328) 1099511627776 := root129_rup_cert (-685225330328 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G008082P03.g.lo = N3.frac (-342612665167) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-685225330334 : Int) * 549755813888 = (-342612665167 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P03AtanValue.lo))) = q11EdgeS001G008082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G008082P03.g.hi = N3.frac (-85653166291) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-685225330328 : Int) * 137438953472 = (-85653166291 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P03AtanValue.hi))) = q11EdgeS001G008082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G008082P03.l.lo = N3.frac (1267862389917) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1267862389917 : Int) * 2199023255552 = (1267862389917 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P03LogValue.lo) = q11EdgeS001G008082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G008082P03.l.hi = N3.frac (1267862389923) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1267862389923 : Int) * 2199023255552 = (1267862389923 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P03LogValue.hi) = q11EdgeS001G008082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G008082P03.a.lo = N3.frac (1674514809865) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1674514809865 : Int) * 1099511627776 = (1674514809865 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G008082P03AtanValue.lo = q11EdgeS001G008082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G008082P03.a.hi = N3.frac (1674514809867) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1674514809867 : Int) * 1099511627776 = (1674514809867 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G008082P03AtanValue.hi = q11EdgeS001G008082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G008082P03_exact : edge (q11EdgeS001G008082X - pinnedEdge 3) q11EdgeS001G008082Y = q11EdgeS001G008082P03 := by
  rw [q11EdgeS001G008082P03U_exact]
  exact q11EdgeS001G008082P03AtU_exact

end Li2Lean.P0.Q11Data
end
